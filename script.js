
'use strict';

// ==========================================
// DATA CORE V6 — CINEMATIC EXPERIENCE
// Custom WebGL 2 Engine
// ==========================================

const $ = s => document.querySelector(s);

const cards = [
    ...document.querySelectorAll('.poster')
];

const canvas = $('#world');
const mist = $('#mist');
const ctx = mist.getContext('2d');

const hero = $('#home');
const main = $('#chapters');
const mode = $('#mode');
const loader = $('#loading');


// ==========================================
// CINEMATIC SETTINGS
// ==========================================

const TAU = Math.PI * 2;

const ANGLE = 1.04;
const ORBIT = 6.1;
const RADIUS = 14;

const TOP = 7.2;
const SPACING = 1.7;

const ARRIVAL = .76;

const FOV = 43 * Math.PI / 180;

const reduced = matchMedia(
    '(prefers-reduced-motion: reduce)'
).matches;

const clamp = (x, a, b) =>
    Math.max(a, Math.min(b, x));

const mix = (a, b, t) =>
    a + (b - a) * t;

const smooth = (a, b, x) => {

    const t = clamp(
        (x - a) / (b - a),
        0,
        1
    );

    return t * t * (3 - 2 * t);
};


// ==========================================
// RANDOM NUMBERS
// ==========================================

let seed = 9182;

function rand() {

    seed = (
        Math.imul(seed, 1664525)
        + 1013904223
    ) >>> 0;

    return seed / 4294967296;
}


// ==========================================
// VECTOR MATHEMATICS
// ==========================================

const add = (a,b) =>
    a.map((v,i) => v+b[i]);

const sub = (a,b) =>
    a.map((v,i) => v-b[i]);

const mul = (a,s) =>
    a.map(v => v*s);

const dot = (a,b) =>
    a.reduce((s,v,i) => s+v*b[i],0);

const cross = (a,b) => [

    a[1]*b[2]-a[2]*b[1],

    a[2]*b[0]-a[0]*b[2],

    a[0]*b[1]-a[1]*b[0]
];

const norm = a =>
    mul(a,1/(Math.hypot(...a)||1));

const polar = (r,y,a) => [

    Math.sin(a)*r,

    y,

    Math.cos(a)*r
];


let W = innerWidth;
let H = innerHeight;

let dpr = 1;
let step = 600;
let p = 0;
let active = 0;

let ready = false;
let immersive = false;

let gl;
let vp;
let eye;

let last = 0;
let boot = 0;

let meshProgram;
let pointProgram;
let bgProgram;
let signProgram;
let signs;

let meshes = [];
let particles = [];


// ==========================================
// 1. CAMERA MATHEMATICS
// ==========================================

function matrix(a,b) {

    const r = new Float32Array(16);

    for(let c=0;c<4;c++) {

        for(let i=0;i<4;i++) {

            for(let k=0;k<4;k++) {

                r[c*4+i] +=
                    a[k*4+i]*b[c*4+k];
            }
        }
    }

    return r;
}


function perspective(fov,aspect,n,f) {

    const q = 1/Math.tan(fov/2);

    const d = 1/(n-f);

    return new Float32Array([

        q/aspect,0,0,0,

        0,q,0,0,

        0,0,(f+n)*d,-1,

        0,0,2*f*n*d,0
    ]);
}


function lookAt(e,t) {

    const z = norm(sub(e,t));

    const x = norm(
        cross([0,1,0],z)
    );

    const y = cross(z,x);

    return new Float32Array([

        x[0],y[0],z[0],0,

        x[1],y[1],z[1],0,

        x[2],y[2],z[2],0,

        -dot(x,e),

        -dot(y,e),

        -dot(z,e),

        1
    ]);
}


function clip(v,w=1) {

    const a = [...v,w];

    const r = [0,0,0,0];

    for(let i=0;i<4;i++) {

        for(let k=0;k<4;k++) {

            r[i] += vp[k*4+i]*a[k];
        }
    }

    return r;
}


function project(v) {

    const q = clip(v);

    return [

        W*(.5+.5*q[0]/q[3]),

        H*(.5-.5*q[1]/q[3]),

        q[3]
    ];
}


// ==========================================
// 2. WEBGL SHADER SYSTEM
// ==========================================

function program(v,f) {

    const p = gl.createProgram();

    for(const [type,source] of [

        [gl.VERTEX_SHADER,v],

        [gl.FRAGMENT_SHADER,f]

    ]) {

        const s = gl.createShader(type);

        gl.shaderSource(s,source);

        gl.compileShader(s);

        if(!gl.getShaderParameter(
            s,
            gl.COMPILE_STATUS
        )) {

            throw Error(
                gl.getShaderInfoLog(s)
            );
        }

        gl.attachShader(p,s);

        gl.deleteShader(s);
    }

    gl.linkProgram(p);

    if(!gl.getProgramParameter(
        p,
        gl.LINK_STATUS
    )) {

        throw Error(
            gl.getProgramInfoLog(p)
        );
    }

    return p;
}


const locations = new WeakMap();


function U(p,n) {

    if(!locations.has(p)) {

        locations.set(p,new Map());
    }

    const m = locations.get(p);

    if(!m.has(n)) {

        m.set(
            n,
            gl.getUniformLocation(p,n)
        );
    }

    return m.get(n);
}


// ==========================================
// METALLIC VERTEX SHADER
// ==========================================

const VS = `#version 300 es

precision highp float;

layout(location=0) in vec3 pos;
layout(location=1) in vec3 normal;

layout(location=2) in vec4 m0;
layout(location=3) in vec4 m1;
layout(location=4) in vec4 m2;
layout(location=5) in vec4 m3;

layout(location=6) in vec4 material;
layout(location=7) in vec2 params;

uniform mat4 vp;

out vec3 world;
out vec3 N;
out vec4 mat;
out vec2 mp;

void main(){

    vec4 w =
        mat4(m0,m1,m2,m3)
        *vec4(pos,1.);

    world=w.xyz;

    N=normalize(

        m0.xyz*normal.x/
        dot(m0.xyz,m0.xyz)

        +

        m1.xyz*normal.y/
        dot(m1.xyz,m1.xyz)

        +

        m2.xyz*normal.z/
        dot(m2.xyz,m2.xyz)
    );

    mat=material;

    mp=params;

    gl_Position=vp*w;
}
`;


// ==========================================
// CINEMATIC METALLIC FRAGMENT SHADER
// ==========================================

const FS = `#version 300 es

precision highp float;

in vec3 world;
in vec3 N;
in vec4 mat;
in vec2 mp;

uniform vec3 eye;

out vec4 frag;


float spot(vec3 r,vec3 d,float k){

    return pow(
        max(dot(r,normalize(d)),0.),
        k
    );
}


vec3 env(vec3 r,float rough){

    float k=mix(55.,7.,rough);

    vec3 c=vec3(.018,.022,.034);


    // Blue metallic reflection

    c+=vec3(.35,.72,1.05)*

        spot(
            r,
            vec3(-1.,.5,.7),
            k*.38
        );


    // Rose and copper reflection

    c+=vec3(1.,.29,.51)*

        spot(
            r,
            vec3(1.,.15,.4),
            k*.48
        );


    // Violet reflection

    c+=vec3(.43,.24,.85)*

        spot(
            r,
            vec3(.4,-.3,-1.),
            k*.42
        );


    // Overhead studio light

    c+=vec3(.72,.84,.95)*

        spot(
            r,
            vec3(-.2,1.,.1),
            k*.75
        );


    // Warm highlights

    c+=vec3(.75,.48,.25)*

        spot(
            r,
            vec3(-.7,-.2,-.8),
            k*.9
        );

    return c;
}


// Approximate microfacet reflection

vec3 light(

    vec3 n,
    vec3 v,
    vec3 l,
    vec3 power,
    vec3 base,
    vec3 f0,
    float metal,
    float rough

){

    l=normalize(l);

    vec3 h=normalize(v+l);

    float nv=max(dot(n,v),.001);

    float nl=max(dot(n,l),0.);

    float nh=max(dot(n,h),0.);

    float a=rough*rough;

    float a2=a*a;

    float d=nh*nh*(a2-1.)+1.;

    float D=a2/

        max(
            3.14159*d*d,
            .0001
        );

    float k=

        (rough+1.)*

        (rough+1.)/8.;

    float G=

        (nv/(nv*(1.-k)+k))

        *

        (nl/max(nl*(1.-k)+k,.001));

    vec3 F=

        f0+

        (1.-f0)*

        pow(
            1.-max(dot(v,h),0.),
            5.
        );

    return (

        (1.-F)*(1.-metal)*base/3.14159

        +

        min(

            D*G*F/
            max(4.*nv*nl,.001),

            vec3(1.4)

        )

    )*power*nl;
}


void main(){

    vec3 n=normalize(N);

    vec3 v=normalize(eye-world);

    if(dot(n,v)<0.)n=-n;


    float metal=mat.a;

    float rough=clamp(mp.x,.14,.85);


    // Brushed metal microstructure

    float brush=

        sin(
            world.y*85.
            +sin(world.x*20.)
        )

        *

        (
            1.-smoothstep(
                .5,
                3.,
                fwidth(world.y*85.)
            )
        );


    vec3 tangent=normalize(

        cross(

            abs(n.y)>.95

                ?vec3(1,0,0)

                :vec3(0,1,0),

            n
        )
    );


    n=normalize(

        n+tangent*brush*.03*metal
    );


    vec3 base=mat.rgb;

    vec3 f0=mix(
        vec3(.04),
        base,
        metal
    );

    float nv=max(dot(n,v),0.);

    vec3 F=

        f0+

        (1.-f0)*pow(1.-nv,5.);


    vec3 c=

        base*vec3(.065,.07,.10)

        +

        env(reflect(-v,n),rough)

        *F*(.78+metal*.6);


    // Blue studio light

    c+=light(

        n,v,

        vec3(-1,.8,.5),

        vec3(.6,1.,1.5),

        base,f0,metal,rough
    );


    // Copper studio light

    c+=light(

        n,v,

        vec3(1,.2,-.2),

        vec3(1.2,.4,.65),

        base,f0,metal,rough
    );


    // Violet backlight

    c+=light(

        n,v,

        vec3(.3,-.6,-1),

        vec3(.5,.3,.95),

        base,f0,metal,rough
    );


    // Iridescent metallic edges

    c+=(

        .5+.5*cos(

            vec3(0,2,4)

            +nv*7.

            +world.y*.2
        )

    )*pow(1.-nv,3.)*metal*.065;


    // Status lights

    c+=base*mp.y;

    c*=1.+brush*.025;


    // Atmospheric depth

    c=mix(

        c,

        vec3(.008,.012,.024),

        1.-exp(
            -length(eye-world)*.008
        )
    );


    // Filmic tone mapping

    c=clamp(

        (c*(2.51*c+.03))

        /

        (c*(2.43*c+.59)+.14),

        0.,

        1.
    );

    frag=vec4(

        pow(c,vec3(1./2.2)),

        1.
    );
}
`;


// ==========================================
// ATMOSPHERIC BACKGROUND
// ==========================================

const BVS = `#version 300 es

out vec2 uv;

void main(){

    vec2 p=vec2(

        float((gl_VertexID<<1)&2),

        float(gl_VertexID&2)
    );

    uv=p;

    gl_Position=vec4(
        p*2.-1.,
        0.,
        1.
    );
}
`;


const BFS = `#version 300 es

precision highp float;

in vec2 uv;

uniform float time;

out vec4 frag;


float h(vec2 p){

    return fract(

        sin(

            dot(
                p,
                vec2(127.1,311.7)
            )

        )*43758.5453
    );
}


float noise(vec2 p){

    vec2 i=floor(p);

    vec2 f=fract(p);

    f=f*f*(3.-2.*f);

    return mix(

        mix(
            h(i),
            h(i+vec2(1,0)),
            f.x
        ),

        mix(
            h(i+vec2(0,1)),
            h(i+vec2(1,1)),
            f.x
        ),

        f.y
    );
}


void main(){

    vec2 a=uv-vec2(.14,.78);

    vec2 b=uv-vec2(.86,.35);

    vec2 d=uv-vec2(.35,.02);


    float n=

        .7*noise(
            uv*5.+time*.008
        )

        +

        .3*noise(uv*13.);


    vec3 c=vec3(.015,.019,.03);


    c+=exp(-dot(a,a)*4.5)

        *vec3(.035,.065,.11)

        *(.45+n);


    c+=exp(-dot(b,b)*5.5)

        *vec3(.02,.075,.07)

        *(.5+n);


    c+=exp(-dot(d,d)*6.)

        *vec3(.095,.035,.11)

        *(.5+n);


    frag=vec4(

        c+h(gl_FragCoord.xy)*.012,

        1.
    );
}
`;


// ==========================================
// INTERACTIVE PARTICLE SHADER
// ==========================================

const PVS = `#version 300 es

precision highp float;

layout(location=0) in vec3 pos;

layout(location=1) in vec4 color;

layout(location=2) in float size;


uniform mat4 vp;

uniform float time;

uniform float dpr;

uniform float aspect;

uniform float flow;

uniform float burst;


uniform vec4 wakes[8];

out vec4 col;


void main(){

    vec3 p=pos;


    // Data signals moving vertically

    if(flow>.5){

        p.y=mod(

            pos.y-time*1.5+16.,

            16.

        )-7.;
    }


    // Natural floating motion

    p.x+=sin(
        time*.25+pos.y*1.3
    )*.11;

    p.z+=cos(
        time*.18+pos.x
    )*.12;

    p.y+=sin(
        time*.29+pos.z
    )*.1;

    p*=1.+burst*.2;


    vec4 q=vp*vec4(p,1.);


    // Interactive cursor displacement field

    if(q.w>0. && flow<.5){

        vec2 screen=q.xy/q.w;

        vec2 stretch=vec2(aspect,1.);

        vec2 push=vec2(0.);


        for(int i=0;i<8;i++){

            vec2 d=

                (screen-wakes[i].xy)

                *stretch;


            float r=length(d);

            vec2 n=d/max(r,.015);


            float f=

                exp(
                    -dot(d,d)/.038
                )

                *wakes[i].z;


            // Radial force and swirling motion

            push+=(

                n+

                vec2(-n.y,n.x)*.45

            )*f*.035;
        }


        q.xy+=

            clamp(

                push,

                vec2(-.18),

                vec2(.18)

            )/stretch*q.w;
    }


    gl_Position=q;


    gl_PointSize=clamp(

        size*dpr*18./max(q.w,1.),

        1.,

        18.*dpr
    );


    col=color;
}
`;


// ==========================================
// ROUND BUBBLE MATERIAL
// ==========================================

const PFS = `#version 300 es

precision highp float;

in vec4 col;

uniform float alpha;

out vec4 frag;


void main(){

    vec2 p=gl_PointCoord*2.-1.;

    float r=length(p);


    if(r>1.)discard;


    float edge=

        1.-smoothstep(.64,1.,r);


    float shine=exp(

        -dot(

            p+vec2(.28,.3),

            p+vec2(.28,.3)

        )*23.
    );


    float rim=exp(

        -pow((r-.78)*10.,2.)
    );


    frag=vec4(

        col.rgb*

        (
            .52+
            .32*(1.-r)+
            .24*rim
        )

        +shine*.42,

        edge*col.a*alpha
    );
}
`;


// ==========================================
// 3D ENGINEERING TEXTURE SHADERS
// ==========================================

const SVS = `#version 300 es

precision highp float;

layout(location=0) in vec3 pos;

layout(location=1) in vec2 tex;

uniform mat4 vp;

out vec2 uv;

void main(){

    uv=tex;

    gl_Position=vp*vec4(pos,1.);
}
`;


const SFS = `#version 300 es

precision highp float;

in vec2 uv;

uniform sampler2D atlas;

out vec4 frag;

void main(){

    frag=texture(atlas,uv);

    if(frag.a<.1)discard;
}
`;


// ==========================================
// 3. SEVEN OSI MODEL LAYERS
// ==========================================

const LEVELS = [

    [
        8.6,
        4.8,
        'APPLICATION',
        'HTTP / DNS / SERVICES'
    ],

    [
        6.65,
        3.85,
        'PRESENTATION',
        'ENCODING / DATA FORMAT'
    ],

    [
        3.85,
        3.05,
        'SESSION',
        'DIALOG / SYNCHRONIZATION'
    ],

    [
        .85,
        2.35,
        'TRANSPORT',
        'TCP / UDP / PORTS'
    ],

    [
        -2.25,
        1.62,
        'NETWORK',
        'IP / ROUTER / PACKETS'
    ],

    [
        -4.90,
        1.04,
        'DATA LINK',
        'MAC / SWITCH / FRAMES'
    ],

    [
        -6.50,
        .56,
        'PHYSICAL',
        'BITS / FIBER / SIGNALS'
    ]
];


// ==========================================
// METALLIC MATERIALS
// ==========================================

const M = {

    steel: [
        .40,.46,.57,
        .96,.21,0
    ],

    silver: [
        .68,.73,.80,
        .95,.19,0
    ],

    black: [
        .065,.075,.10,
        .8,.30,0
    ],

    copper: [
        .61,.32,.24,
        .93,.23,0
    ],

    purple: [
        .34,.21,.39,
        .92,.22,0
    ],

    pink: [
        .57,.20,.39,
        .35,.26,.32
    ],

    blue: [
        .16,.39,.55,
        .35,.24,.29
    ],

    gold: [
        .54,.37,.19,
        .85,.28,0
    ],

    board: [
        .045,.18,.16,
        .45,.34,0
    ],

    floor: [
        .14,.13,.20,
        .7,.36,0
    ]
};


const groups = {

    ring: [],

    disc: [],

    pipe: [],

    box: []
};


const ringProfile = [

    [.70,-.5],

    [.94,-.5],

    [1,-.32],

    [1,.30],

    [.94,.5],

    [.70,.5],

    [.66,.35],

    [.66,-.35],

    [.70,-.5]
];


const discProfile = [

    [0,-.5],

    [.90,-.5],

    [1,-.36],

    [1,.36],

    [.90,.5],

    [0,.5]
];


const pipeProfile = [

    [0,-.5],

    [1,-.5],

    [1,.5],

    [0,.5]
];


// ==========================================
// HIGH DETAIL GEOMETRY
// ==========================================

function lathe(profile,n) {

    const out = [];


    for(
        let k=0;
        k<profile.length-1;
        k++
    ) {

        const [r1,y1] = profile[k];

        const [r2,y2] = profile[k+1];

        const [nr,ny] = norm([

            y2-y1,

            r1-r2
        ]);


        const v = (r,y,a) => [

            r*Math.cos(a),

            y,

            r*Math.sin(a),

            nr*Math.cos(a),

            ny,

            nr*Math.sin(a)
        ];


        for(let i=0;i<n;i++) {

            const a=i*TAU/n;

            const b=(i+1)*TAU/n;

            const A=v(r1,y1,a);

            const B=v(r1,y1,b);

            const C=v(r2,y2,b);

            const D=v(r2,y2,a);


            out.push(

                ...A,...B,...C,

                ...A,...C,...D
            );
        }
    }

    return new Float32Array(out);
}


function cube() {

    const out=[];


    for(let axis=0;axis<3;axis++) {

        for(const s of [-1,1]) {

            const n=[0,0,0];

            n[axis]=s;


            const v=(x,y)=>{

                const p=[0,0,0];

                p[axis]=s*.5;

                p[(axis+1)%3]=x*.5;

                p[(axis+2)%3]=y*.5;

                return [...p,...n];
            };


            out.push(

                ...v(-1,-1),

                ...v(1,-1),

                ...v(1,1),

                ...v(-1,-1),

                ...v(1,1),

                ...v(-1,1)
            );
        }
    }

    return new Float32Array(out);
}


function instance(kind,c,x,y,z,m) {

    groups[kind].push(

        ...x,0,

        ...y,0,

        ...z,0,

        ...c,1,

        ...m
    );
}


function part(

    kind,m,

    x,y,z,

    sx,sy,sz,

    a=0

) {

    instance(

        kind,

        [x,y,z],

        [
            Math.cos(a)*sx,
            0,
            -Math.sin(a)*sx
        ],

        [0,sy,0],

        [
            Math.sin(a)*sz,
            0,
            Math.cos(a)*sz
        ],

        m
    );
}


function pipe(a,b,r,m) {

    const d=sub(b,a);

    const len=Math.hypot(...d);

    if(len<.001)return;


    const y=norm(d);


    const x=norm(

        cross(

            Math.abs(y[1])>.95

                ?[1,0,0]

                :[0,1,0],

            y
        )
    );


    const z=cross(x,y);


    instance(

        'pipe',

        mul(add(a,b),.5),

        mul(x,r),

        mul(y,len),

        mul(z,r),

        m
    );
}


function path(q,r,m) {

    for(let j=1;j<q.length;j++) {

        pipe(
            q[j-1],
            q[j],
            r,
            m
        );
    }
}


// ==========================================
// IS 312 — LAYER-SPECIFIC EQUIPMENT
// ==========================================

function equipment(i,y,r) {

    for(let j=0;j<6;j++) {

        const a=j*TAU/6+.2;

        const q=polar(
            r*.66,
            y+.32,
            a
        );

        const s=Math.min(.66,r*.35);


        const tangent=[

            Math.cos(a),

            0,

            -Math.sin(a)
        ];


        const out=polar(1,0,a);


        // Hardware enclosure

        part(

            'box',

            M.black,

            ...q,

            s*1.8,.22,s,

            a
        );


        // Circuit board

        part(

            'box',

            M.board,

            q[0],

            q[1]+.13,

            q[2],

            s*1.6,.03,s*.9,

            a
        );


        // Network and electronic ports

        const n=

            i===5?8:

            i===4?4:

            5;


        for(let k=0;k<n;k++) {

            const pin=add(

                add(
                    q,
                    mul(out,s*.51)
                ),

                mul(

                    tangent,

                    (k-(n-1)/2)

                    *s*1.5/n
                )
            );


            part(

                'box',

                M.silver,

                ...pin,

                s*.15,.085,.035,

                a
            );


            const led=add(
                pin,
                [0,.065,0]
            );


            part(

                'box',

                k%3?M.blue:M.pink,

                ...led,

                .024,.025,.035,

                a
            );
        }


        // LAYER 3 — NETWORK
        // Stylized router antennas

        if(i===4) {

            for(const side of [-1,1]) {

                const b=add(

                    q,

                    mul(
                        tangent,
                        side*s*.66
                    )
                );


                pipe(

                    add(b,[0,.12,0]),

                    add(b,[0,.47,0]),

                    .022,

                    M.steel
                );
            }


        // LAYER 1 — PHYSICAL
        // Optical and metallic cables

        }else if(i===6) {

            for(let k=0;k<3;k++) {

                const b=add(

                    q,

                    mul(
                        tangent,
                        (k-1)*s*.4
                    )
                );


                pipe(

                    b,

                    add(b,[0,-.35,0]),

                    .023,

                    k===1
                        ?M.blue
                        :M.copper
                );
            }


        // APPLICATION / PRESENTATION
        // Miniature processing modules

        }else if(i===0||i===1) {

            for(let k=0;k<4;k++) {

                part(

                    'box',

                    M.steel,

                    q[0],

                    q[1]+.16+k*.055,

                    q[2],

                    s*1.3,.025,s*.72,

                    a
                );
            }
        }
    }
}


// ==========================================
// DATA CORE CONSTRUCTION
// ==========================================

function buildCore() {

    LEVELS.forEach(([y,r],i)=>{


        // Main architectural plates

        part(
            'ring',M.black,
            0,y+.06,0,
            r,.35,r
        );

        part(
            'ring',M.steel,
            0,y+.18,0,
            r*1.015,.11,r*1.015
        );

        part(
            'ring',M.copper,
            0,y-.15,0,
            r*.98,.09,r*.98
        );

        part(
            'disc',M.black,
            0,y,0,
            r*.73,.20,r*.73
        );

        part(
            'disc',M.purple,
            0,y+.13,0,
            r*.60,.09,r*.60
        );


        // Precision-machined edges

        for(let k=0;k<3;k++) {

            const rr=r*(1.007-k*.018);

            part(

                'ring',

                k===1
                    ?M.copper
                    :M.silver,

                0,

                y-.06-k*.065,

                0,

                rr,.025,rr
            );
        }


        // Bolts and status indicators

        const n=
            Math.round(52*r/4.8)+12;


        for(let j=0;j<n;j++) {

            const a=j*TAU/n;


            part(

                'disc',

                M.gold,

                ...polar(
                    r*.94,
                    y+.25,
                    a
                ),

                .044,.075,.044
            );


            part(

                'box',

                j%9===0
                    ?M.pink
                    :M.black,

                ...polar(
                    r*.994,
                    y,
                    a
                ),

                .10,.13,.10,

                a
            );


            if(j%3===0) {

                part(

                    'box',

                    M.silver,

                    ...polar(
                        r*.79,
                        y+.29,
                        a
                    ),

                    .09,.09,.17,

                    a
                );
            }
        }


        // IS 312 hardware components

        equipment(i,y,r);


        if(i===LEVELS.length-1)return;


        const [ny,nr]=LEVELS[i+1];

        const gap=y-ny;


        // Structural support columns

        for(let j=0;j<8;j++) {

            const a=j*TAU/8+.15*i;

            const rr=nr*.92;


            pipe(

                polar(rr,y-.28,a),

                polar(rr,ny+.22,a),

                .05,

                M.steel
            );


            for(const h of [

                y-.4,

                ny+.38

            ]) {

                part(

                    'disc',

                    M.gold,

                    ...polar(rr,h,a),

                    .088,.13,.088
                );
            }
        }


        // Dense precision cable architecture

        const cables=

            Math.round(36*r/4.8)+20;


        for(let j=0;j<cables;j++) {

            const a=

                j*TAU/cables+i*.19;


            const rr=

                r*(.33+rand()*.61);


            const ri=

                nr*(.35+rand()*.57);


            const bend=

                ny+gap*(.25+rand()*.35);


            const finish=

                ny+.24+rand()*gap*.18;


            const m=

                j%5===0

                    ?M.copper

                    :j%4===0

                        ?M.purple

                        :M.silver;


            path([

                polar(rr,y-.24,a),

                polar(rr,bend+.12,a),

                polar(rr-.05,bend+.04,a),

                polar(ri+.04,bend,a),

                polar(ri,bend-.08,a),

                polar(ri,finish,a)

            ],

                .012+rand()*.012,

                m
            );


            if(j%3===0) {

                part(

                    'disc',

                    M.gold,

                    ...polar(rr,y-.48,a),

                    .04,.16,.04
                );
            }
        }


        // Ribbed electronic components

        for(let j=0;j<12;j++) {

            const a=j*TAU/12+.15;

            const rr=nr*.68;

            const q=polar(

                rr,

                ny+gap*.47,

                a
            );

            const h=gap*.30;


            part(

                'box',

                M.black,

                ...q,

                .15,h,.16,

                a
            );


            for(let k=0;k<8;k++) {

                part(

                    'box',

                    k%2
                        ?M.steel
                        :M.copper,

                    q[0],

                    q[1]+(k-3.5)*h/8,

                    q[2],

                    .20,.027,.21,

                    a
                );
            }


            // Additional cable bundles

            for(let k=0;k<3;k++) {

                const aa=a+(k-1)*.035;


                path([

                    polar(r*.79,y-.25,aa),

                    polar(
                        r*.79,
                        ny+gap*.50,
                        aa
                    ),

                    polar(
                        nr*.8,
                        ny+gap*.24,
                        aa
                    ),

                    polar(nr*.8,ny+.25,aa)

                ],

                    .011,

                    k%2
                        ?M.copper
                        :M.purple
                );
            }
        }
    });


    // Central spine

    part(
        'disc',M.black,
        0,-.1,0,
        .24,16.7,.24
    );


    part(
        'disc',M.steel,
        0,-6.85,0,
        .39,.37,.39
    );


    part(
        'disc',M.pink,
        0,-7.22,0,
        .095,.35,.095
    );


    // Lower platform

    part(
        'disc',M.floor,
        0,-8.25,0,
        7.2,.28,7.2
    );


    for(let j=0;j<9;j++) {

        const r=1.3+j*.68;


        part(

            'ring',

            j%3===0

                ?M.copper

                :j%2

                    ?M.steel

                    :M.purple,

            0,

            -8.02+j*.004,

            0,

            r,.045,r
        );
    }


    part(
        'disc',M.black,
        0,-7.89,0,
        1.55,.19,1.55
    );


    part(
        'disc',M.pink,
        0,-7.61,0,
        .23,.06,.23
    );


    for(let j=0;j<72;j++) {

        part(

            'box',

            j%9===0
                ?M.blue
                :M.black,

            ...polar(
                6.7,
                -8.04,
                j*TAU/72
            ),

            .22,.06,.11,

            j*TAU/72
        );
    }
}


// ==========================================
// GPU INSTANCING
// ==========================================

function uploadMesh(data,instances) {

    const vao=gl.createVertexArray();

    gl.bindVertexArray(vao);


    gl.bindBuffer(

        gl.ARRAY_BUFFER,

        gl.createBuffer()
    );


    gl.bufferData(

        gl.ARRAY_BUFFER,

        data,

        gl.STATIC_DRAW
    );


    for(let i=0;i<2;i++) {

        gl.enableVertexAttribArray(i);


        gl.vertexAttribPointer(

            i,3,gl.FLOAT,false,

            24,

            i*12
        );
    }


    gl.bindBuffer(

        gl.ARRAY_BUFFER,

        gl.createBuffer()
    );


    gl.bufferData(

        gl.ARRAY_BUFFER,

        new Float32Array(instances),

        gl.STATIC_DRAW
    );


    for(let i=2;i<=7;i++) {

        gl.enableVertexAttribArray(i);


        gl.vertexAttribPointer(

            i,

            i===7?2:4,

            gl.FLOAT,

            false,

            88,

            i<6

                ?(i-2)*16

                :i===6

                    ?64

                    :80
        );


        gl.vertexAttribDivisor(i,1);
    }


    return {

        vao,

        vertices:data.length/6,

        count:instances.length/22
    };
}


// ==========================================
// 4. REAL 3D ENGINEERING LABELS
// ==========================================

function createSigns() {

    const c=document.createElement('canvas');

    c.width=512;

    c.height=896;


    const g=c.getContext('2d');

    const data=[];


    LEVELS.forEach(([y,r,name,desc],i)=>{

        const sy=i*128;


        // Dark industrial nameplate

        g.fillStyle='#101b28';

        g.fillRect(0,sy,512,128);


        g.strokeStyle='#7397ac';

        g.lineWidth=3;

        g.strokeRect(4,sy+4,504,120);


        // Layer title

        g.fillStyle='#d4e4ed';

        g.font='bold 29px monospace';

        g.fillText(

            `L${7-i} / ${name}`,

            18,

            sy+44
        );


        // Protocol and hardware examples

        g.fillStyle='#8db6cc';

        g.font='23px monospace';

        g.fillText(

            desc,

            18,

            sy+87
        );


        const width=Math.min(2.2,r*1.6);

        const height=width*.25;


        // Four labels physically mounted
        // around each circular tier

        for(let j=0;j<4;j++) {

            const a=j*TAU/4+.25;

            const center=polar(

                r*1.035,

                y-.015,

                a
            );


            const right=[

                Math.cos(a),

                0,

                -Math.sin(a)
            ];


            const v=(x,z,u,vv)=>[

                ...add(

                    add(

                        center,

                        mul(right,x*width)
                    ),

                    [0,z*height,0]
                ),

                u,

                (sy+vv*128)/896
            ];


            const A=v(-.5,-.5,0,1);

            const B=v(.5,-.5,1,1);

            const C=v(.5,.5,1,0);

            const D=v(-.5,.5,0,0);


            data.push(

                ...A,...B,...C,

                ...A,...C,...D
            );
        }
    });


    const texture=gl.createTexture();


    gl.bindTexture(

        gl.TEXTURE_2D,

        texture
    );


    gl.texImage2D(

        gl.TEXTURE_2D,

        0,

        gl.RGBA,

        gl.RGBA,

        gl.UNSIGNED_BYTE,

        c
    );


    gl.texParameteri(

        gl.TEXTURE_2D,

        gl.TEXTURE_MIN_FILTER,

        gl.LINEAR_MIPMAP_LINEAR
    );


    gl.texParameteri(

        gl.TEXTURE_2D,

        gl.TEXTURE_MAG_FILTER,

        gl.LINEAR
    );


    gl.generateMipmap(gl.TEXTURE_2D);


    const vao=gl.createVertexArray();

    gl.bindVertexArray(vao);


    gl.bindBuffer(

        gl.ARRAY_BUFFER,

        gl.createBuffer()
    );


    gl.bufferData(

        gl.ARRAY_BUFFER,

        new Float32Array(data),

        gl.STATIC_DRAW
    );


    gl.enableVertexAttribArray(0);

    gl.vertexAttribPointer(

        0,3,gl.FLOAT,false,20,0
    );


    gl.enableVertexAttribArray(1);

    gl.vertexAttribPointer(

        1,2,gl.FLOAT,false,20,12
    );


    return {

        vao,

        texture,

        count:data.length/5
    };
}


// ==========================================
// READABLE TECHNICAL CALLOUTS
// ==========================================

const tags=LEVELS.map(

    ([y,r,name,desc],i)=>{

        const tag=document.createElement('div');

        tag.className='osi-tag';


        const title=document.createElement('strong');

        const text=document.createElement('small');


        title.textContent=

            `L${7-i} / ${name}`;


        text.textContent=desc;


        tag.append(title,text);

        $('#osi-layer').append(tag);


        return tag;
    }
);


function updateLabels(a) {

    LEVELS.forEach(([y,r],i)=>{

        const q=project(

            polar(
                r*1.04,
                y,
                a-1.22
            )
        );


        const alpha=q[2]>0

            ?smooth(ARRIVAL,1,p)

                *

                (
                    1-smooth(

                        H*.30,

                        H*.47,

                        Math.abs(q[1]-H*.5)
                    )
                )

            :0;


        tags[i].style.left=

            `${q[0]-18}px`;


        tags[i].style.top=

            `${q[1]}px`;


        tags[i].style.opacity=

            q[0]>155

                ?alpha*.9

                :0;
    });
}


// ==========================================
// 5. INTERACTIVE BUBBLES
// ==========================================

function coreRadius(y) {

    for(
        let i=0;
        i<LEVELS.length-1;
        i++
    ) {

        const a=LEVELS[i];

        const b=LEVELS[i+1];


        if(y<=a[0]&&y>=b[0]) {

            return mix(

                a[1],

                b[1],

                (a[0]-y)/(a[0]-b[0])
            );
        }
    }


    return y>8.6?4.8:.56;
}


function makeParticles(

    count,

    cloud=false,

    flow=false

) {

    const data=[];


    const palette=[

        [.38,.65,.82],

        [.61,.40,.70],

        [.74,.43,.61],

        [.37,.67,.60],

        [.76,.62,.40],

        [.57,.57,.82]
    ];


    for(let i=0;i<count;i++) {

        let y=rand()*17.5-8;

        let a=rand()*TAU;

        let r=4+rand()*13;


        if(flow) {

            r=.45+rand()*1.2;

            y=rand()*16-7;


        }else if(cloud) {

            y=5+(rand()-.5)*7;

            r=2.5+rand()*6;


        }else if(rand()<.82) {


            // Organic particle clusters

            a=

                Math.floor(rand()*5)

                *TAU/5

                +y*.31

                +(rand()-.5)*.85;


            r=

                coreRadius(y)

                +.20

                +Math.pow(rand(),2)*2.1;
        }


        const color=flow

            ?[.79,.63,.84]

            :palette[

                Math.floor(
                    rand()*palette.length
                )
            ];


        data.push(

            ...polar(r,y,a),

            ...color,

            .22+rand()*.63,

            flow

                ?2.4

                :1.2+Math.pow(rand(),2.7)*6.
        );
    }


    const vao=gl.createVertexArray();

    gl.bindVertexArray(vao);


    gl.bindBuffer(

        gl.ARRAY_BUFFER,

        gl.createBuffer()
    );


    gl.bufferData(

        gl.ARRAY_BUFFER,

        new Float32Array(data),

        gl.STATIC_DRAW
    );


    for(const [i,n,o] of [

        [0,3,0],

        [1,4,12],

        [2,1,28]

    ]) {

        gl.enableVertexAttribArray(i);


        gl.vertexAttribPointer(

            i,n,gl.FLOAT,false,32,o
        );
    }


    return {

        vao,

        count,

        cloud,

        flow
    };
}


// ==========================================
// PARTICLE INTERACTION FIELD
// ==========================================

const wakes=[];

const sparks=[];

let pointer=null;

let lastWake=0;

let lastSpark=0;


const wakeData=new Float32Array(32);


function updateWakes(t) {

    wakeData.fill(0);


    wakes.forEach((w,i)=>{

        wakeData[i*4]=w.x;

        wakeData[i*4+1]=w.y;


        // Gradually weakening displacement

        wakeData[i*4+2]=

            w.power

            *Math.exp(-(t-w.t)*2.3);
    });
}


// ==========================================
// 6. PROCEDURAL ATMOSPHERIC SMOKE
// ==========================================

let puffs=[];


function noise(x,y,s) {

    const h=(a,b)=>{

        const n=Math.sin(

            a*127.1

            +b*311.7

            +s*74.7

        )*43758.5453;


        return n-Math.floor(n);
    };


    const i=Math.floor(x);

    const j=Math.floor(y);

    const u=smooth(0,1,x-i);

    const v=smooth(0,1,y-j);


    return mix(

        mix(
            h(i,j),
            h(i+1,j),
            u
        ),

        mix(
            h(i,j+1),
            h(i+1,j+1),
            u
        ),

        v
    );
}


function smokeTexture(color,s) {

    const c=document.createElement('canvas');

    c.width=c.height=160;


    const g=c.getContext('2d');

    const img=g.createImageData(160,160);


    for(let y=0;y<160;y++) {

        for(let x=0;x<160;x++) {


            const r=Math.hypot(

                x/80-1,

                y/80-1
            );


            const n=

                .55*noise(x/28,y/28,s)

                +

                .28*noise(x/13,y/13,s+4)

                +

                .17*noise(x/6,y/6,s+9);


            const k=(y*160+x)*4;


            img.data[k]=color[0];

            img.data[k+1]=color[1];

            img.data[k+2]=color[2];


            img.data[k+3]=

                Math.pow(

                    Math.max(0,1-r),

                    1.65

                )

                *(.15+.85*n)

                *72;
        }
    }


    g.putImageData(img,0,0);

    return c;
}


const smokeTextures=[

    smokeTexture(
        [105,74,163],
        1
    ),

    smokeTexture(
        [72,102,145],
        7
    ),

    smokeTexture(
        [120,66,130],
        12
    )
];


function resetSmoke() {

    puffs=Array.from(

        {length:64},

        (_,i)=>{

            const x=

                W*(-.13+rand()*1.26);


            const y=

                H*(.78+rand()*.30);


            return {

                x,

                y,

                bx:x,

                by:y,

                vx:0,

                vy:0,

                s:H*(.25+rand()*.45),

                a:rand()*TAU,

                phase:rand()*TAU,

                tex:smokeTextures[i%3]
            };
        }
    );
}


// ==========================================
// CURSOR PHYSICS
// ==========================================

addEventListener('pointermove',e=>{


    if(

        !immersive

        ||

        e.pointerType==='touch'

    )return;


    const x=e.clientX;

    const y=e.clientY;

    const t=performance.now()/1000;


    const old=pointer;

    pointer={x,y};


    if(!old)return;


    let dx=x-old.x;

    let dy=y-old.y;


    const speed=Math.hypot(dx,dy);


    if(speed<.5)return;


    if(speed>40) {

        dx*=40/speed;

        dy*=40/speed;
    }


    // Bubbles respond to a wide cursor field

    if(t-lastWake>.035) {

        wakes.unshift({

            x:x/W*2-1,

            y:1-y/H*2,

            power:Math.min(1.2,speed/20),

            t
        });


        if(wakes.length>8) {

            wakes.pop();
        }


        lastWake=t;
    }


    // ======================================
    // INTRO ONLY — FLYING SPARKS
    // ======================================

    if(

        p<ARRIVAL

        &&

        scrollY/step<ARRIVAL

    ) {

        if(t-lastSpark>.04) {


            for(let j=0;j<2;j++) {


                sparks.push({

                    x,

                    y,

                    t,

                    a:rand()*TAU,

                    s:65+rand()*120,

                    phase:rand()*TAU,

                    color:j

                        ?'202,172,228'

                        :'162,216,235'
                });
            }


            if(sparks.length>120) {

                sparks.splice(

                    0,

                    sparks.length-120
                );
            }


            lastSpark=t;
        }

        return;
    }


    // ======================================
    // GALLERY ONLY — SMOKE TURBULENCE
    // ======================================

    const reach=clamp(

        H*.30,

        170,

        350
    );


    for(const f of puffs) {


        const rx=f.x-x;

        const ry=f.y-y;


        const r=Math.hypot(rx,ry);


        const n=1/Math.max(r,1);


        // Soft influence across nearby clouds

        const k=Math.exp(

            -r*r/

            (reach*reach*1.25)
        );


        // Directional air drag
        // Radial displacement
        // Rotational turbulence

        f.vx+=k*(

            dx*5

            +

            (rx-ry*.8)

            *n

            *Math.min(speed,40)

            *3
        );


        f.vy+=k*(

            dy*5

            +

            (ry+rx*.8)

            *n

            *Math.min(speed,40)

            *3
        );


        const v=Math.hypot(

            f.vx,

            f.vy
        );


        if(v>430) {

            f.vx*=430/v;

            f.vy*=430/v;
        }
    }

},{passive:true});


// ==========================================
// FLOATING DIGITAL JELLYFISH
// ==========================================

function creatures(t) {

    for(let i=0;i<3;i++) {

        const x=W*(

            .53+

            .40*Math.sin(
                t*.13+i*2.1
            )
        );


        const y=H*(

            .29+

            .22*Math.cos(
                t*.17+i*1.8
            )
        );


        const r=

            (20+i*8)

            *(1+.10*Math.sin(t*1.5+i));


        ctx.save();

        ctx.translate(x,y);


        ctx.globalAlpha=

            .45

            *(1-smooth(.2,ARRIVAL,p));


        const g=ctx.createRadialGradient(

            -r*.2,

            -r*.35,

            0,

            0,

            0,

            r*1.2
        );


        g.addColorStop(
            0,
            '#d0d5f388'
        );


        g.addColorStop(
            1,
            '#506eaa10'
        );


        ctx.fillStyle=g;

        ctx.strokeStyle='#b4d4ea55';


        ctx.beginPath();


        ctx.ellipse(

            0,0,

            r,

            r*.60,

            0,

            Math.PI,

            TAU
        );


        ctx.quadraticCurveTo(

            0,

            r*.3,

            -r,

            0
        );


        ctx.fill();

        ctx.stroke();


        // Moving translucent tentacles

        for(let j=0;j<9;j++) {

            const a=(j-4)*r*.20;


            ctx.beginPath();

            ctx.moveTo(a,0);


            ctx.bezierCurveTo(

                a+Math.sin(t+j)*8,

                r*.8,

                a-9,

                r*1.6,

                a+Math.cos(t+j)*12,

                r*2.5
            );


            ctx.stroke();
        }


        ctx.restore();
    }


    // Intro emblem travels away from viewer

    const age=t-boot;


    if(age<1.5&&p<.08) {


        const r=

            70*mix(

                3,

                .55,

                smooth(0,1.25,age)
            );


        ctx.save();


        ctx.globalAlpha=

            .8*

            (1-smooth(.8,1.5,age));


        ctx.translate(W*.5,H*.5);


        ctx.strokeStyle='#bad4e4';

        ctx.lineWidth=3;


        ctx.beginPath();

        ctx.arc(0,0,r,0,TAU);

        ctx.stroke();


        ctx.font=

            `500 ${r*.75}px Arial`;


        ctx.textAlign='center';

        ctx.textBaseline='middle';

        ctx.fillStyle='#cddcea';


        ctx.fillText('AB',0,0);


        ctx.restore();
    }
}


// ==========================================
// ATMOSPHERIC ANIMATION
// ==========================================

function drawEffects(t,dt) {


    ctx.clearRect(0,0,W,H);


    // Intro environment

    if(p<ARRIVAL) {


        creatures(t);


        while(

            sparks.length

            &&

            t-sparks[0].t>5

        ) {

            sparks.shift();
        }


        for(const s of sparks) {


            const age=t-s.t;


            const alpha=

                1-smooth(3.5,5,age);


            const at=a=>[

                s.x+

                Math.cos(s.a)*s.s*a

                +

                Math.sin(
                    a*2+s.phase
                )*18*a,


                s.y+

                Math.sin(s.a)*s.s*a

                +

                Math.cos(
                    a*1.7+s.phase
                )*15*a
            ];


            ctx.lineCap='round';


            // Curved luminous trails

            for(let j=0;j<16;j++) {

                const a=at(

                    Math.max(
                        0,
                        age-j*.035
                    )
                );


                const b=at(

                    Math.max(
                        0,
                        age-(j+1)*.035
                    )
                );


                ctx.strokeStyle=

                    `rgba(${s.color},${alpha*(1-j/16)*.65})`;


                ctx.lineWidth=1.3;


                ctx.beginPath();

                ctx.moveTo(...a);

                ctx.lineTo(...b);

                ctx.stroke();
            }


            // Bright moving head

            const h=at(age);


            ctx.fillStyle=

                `rgba(228,239,250,${alpha})`;


            ctx.beginPath();

            ctx.arc(

                h[0],

                h[1],

                1.7,

                0,

                TAU
            );


            ctx.fill();
        }


        return;
    }


    // Gallery environment

    sparks.length=0;


    const fade=smooth(

        ARRIVAL,

        1.1,

        p
    );


    for(const f of puffs) {


        // Natural ambient movement

        const bx=

            f.bx+

            Math.sin(

                t*.16+f.phase

            )*W*.045;


        const by=

            f.by+

            Math.cos(

                t*.19+f.phase

            )*H*.025;


        // Atmospheric restoration

        f.vx+=(bx-f.x)*1.65*dt;

        f.vy+=(by-f.y)*1.65*dt;


        // Air resistance

        const drag=Math.exp(-1.8*dt);


        f.vx*=drag;

        f.vy*=drag;


        // Persistent physical displacement

        f.x+=f.vx*dt;

        f.y+=f.vy*dt;


        f.a+=dt*.045;


        const speed=Math.hypot(

            f.vx,

            f.vy
        );


        const stretch=

            1+

            Math.min(
                speed/650,
                .45
            );


        ctx.save();


        ctx.translate(f.x,f.y);


        ctx.rotate(

            f.a+f.vx*.001
        );


        ctx.globalAlpha=fade*.87;


        ctx.drawImage(

            f.tex,

            -f.s*stretch*.5,

            -f.s*.4,

            f.s*stretch,

            f.s*.8
        );


        ctx.restore();
    }
}


// ==========================================
// 7. GLASS PANELS IN REAL 3D COORDINATES
// ==========================================

const hover=cards.map(()=>({

    value:0,

    from:0,

    to:0,

    elapsed:0,

    duration:1
}));


const sizes=cards.map(()=>({

    w:0,

    h:0
}));


let hovered=-1;


// Track panel dimensions without
// changing their actual content.

const observer=new ResizeObserver(entries=>{


    for(const e of entries) {


        const i=cards.indexOf(e.target);


        if(i>=0) {

            sizes[i]={

                w:e.target.offsetWidth,

                h:e.target.offsetHeight
            };
        }
    }
});


cards.forEach((card,i)=>{


    observer.observe(card);


    card.addEventListener(

        'pointerenter',

        ()=>{

            hovered=i;
        }
    );


    card.addEventListener(

        'pointerleave',

        ()=>{

            if(hovered===i) {

                hovered=-1;
            }
        }
    );


    card.addEventListener(

        'pointermove',

        e=>{

            const r=

                card.getBoundingClientRect();


            card.style.setProperty(

                '--lx',

                `${100*(e.clientX-r.left)/Math.max(r.width,1)}%`
            );


            card.style.setProperty(

                '--ly',

                `${100*(e.clientY-r.top)/Math.max(r.height,1)}%`
            );
        }
    );
});


// ==========================================
// SMOOTH GLASS HOVER
// ==========================================

function hoverAmount(i,dt) {

    const h=hover[i];


    const target=

        hovered===i?1:0;


    if(target!==h.to) {


        h.from=h.value;

        h.to=target;

        h.elapsed=0;


        // Forward: 1.8 seconds
        // Backward: 1 second

        h.duration=target?1.8:1;
    }


    h.elapsed+=dt;


    h.value=mix(

        h.from,

        h.to,

        smooth(

            0,

            h.duration,

            h.elapsed
        )
    );


    return h.value;
}


// ==========================================
// PROJECTIVE MATRIX FOR GLASS SURFACES
// ==========================================

function panelTransform(center,a,w,h) {


    const focal=

        H/(2*Math.tan(FOV/2));


    const unit=

        (RADIUS-ORBIT)/focal;


    // The panel is tangent to the circle.

    const X=mul([

        Math.cos(a),

        0,

        -Math.sin(a)

    ],unit);


    const Y=[0,-unit,0];


    const origin=sub(

        sub(

            center,

            mul(X,w/2)
        ),

        mul(Y,h/2)
    );


    const c0=clip(X,0);

    const c1=clip(Y,0);

    const c3=clip(origin);


    const d=clip(center)[3];


    if(d<=0)return null;


    const column=c=>[

        W*.5*(c[0]+c[3])/d,

        H*.5*(c[3]-c[1])/d,

        0,

        c[3]/d
    ];


    return `matrix3d(${[

        ...column(c0),

        ...column(c1),

        0,0,1,0,

        ...column(c3)

    ].join(',')})`;
}


// ==========================================
// CONTINUOUS SPIRAL POSTER MOVEMENT
// ==========================================

function updateCards(ch,a,dt) {


    active=clamp(

        Math.round(ch),

        0,

        cards.length-1
    );


    // No cards during the approach phase.

    const arrival=smooth(

        ARRIVAL,

        1,

        p
    );


    cards.forEach((card,i)=>{


        // Fixed angular position around the core

        const angle=i*ANGLE;


        const center=polar(

            ORBIT,

            TOP-i*SPACING,

            angle
        );


        // Smooth movement toward viewer

        const h=hoverAmount(i,dt);


        const moved=add(

            center,

            mul(

                norm(sub(eye,center)),

                h*.65
            )
        );


        const q=project(moved);


        // Determine if the panel faces the camera.

        const normal=polar(1,0,angle);


        const facing=dot(

            normal,

            norm(sub(eye,center))
        );


        // Continuous fade at the sides
        // and while moving behind the tower.

        const opacity=

            arrival

            *

            smooth(.01,.40,facing)

            *

            (

                1-smooth(

                    1.15,

                    1.65,

                    Math.abs(ch-i)
                )
            );


        const visible=

            opacity>.002

            &&

            q[2]>0;


        card.classList.toggle(

            'visible',

            visible
        );


        card.classList.toggle(

            'interactive',

            visible&&opacity>.4
        );


        card.classList.toggle(

            'active',

            i===active
        );


        card.inert=

            !visible

            ||

            opacity<.4;


        card.style.opacity=

            visible?opacity:0;


        if(!visible) {


            if(hovered===i) {

                hovered=-1;
            }


            return;
        }


        const w=

            sizes[i].w

            ||

            card.offsetWidth;


        const h2=

            sizes[i].h

            ||

            card.offsetHeight;


        const transform=panelTransform(

            moved,

            angle,

            w,

            h2
        );


        if(!transform)return;


        card.style.transformOrigin='0 0';


        card.style.transform=transform;


        // Sort by actual camera depth

        card.style.zIndex=String(

            1000-Math.round(q[2]*20)
        );
    });
}


// ==========================================
// 8. FULLSCREEN LAYOUT
// ==========================================

function resize() {


    const oldStep=step;

    const oldScroll=scrollY;


    W=innerWidth;

    H=innerHeight;


    step=Math.max(

        360,

        H*.74
    );


    dpr=Math.min(

        devicePixelRatio||1,

        1.5
    );


    canvas.width=Math.round(W*dpr);

    canvas.height=Math.round(H*dpr);


    mist.width=Math.round(W*dpr);

    mist.height=Math.round(H*dpr);


    ctx.setTransform(

        dpr,0,

        0,dpr,

        0,0
    );


    if(gl) {

        gl.viewport(

            0,

            0,

            canvas.width,

            canvas.height
        );
    }


    resetSmoke();


    if(immersive) {


        if(W<900) {

            setMode(false);

            mode.hidden=true;

            return;
        }


        main.style.setProperty(

            '--height',

            `${H+step*cards.length}px`
        );


        scrollTo(

            0,

            oldScroll/oldStep*step
        );
    }


    mode.hidden=

        !ready

        ||

        W<900

        ||

        reduced;
}


// ==========================================
// CLASSIC VIEW FALLBACK
// ==========================================

function setMode(on) {


    immersive=

        on

        &&

        ready

        &&

        W>=900

        &&

        !reduced;


    document.body.classList.toggle(

        'immersive',

        immersive
    );


    document.documentElement.classList.toggle(

        'immersive-root',

        immersive
    );


    mode.textContent=immersive

        ?'Classic View'

        :'3D Experience';


    mode.setAttribute(

        'aria-pressed',

        String(immersive)
    );


    hovered=-1;

    pointer=null;


    if(immersive) {


        main.style.setProperty(

            '--height',

            `${H+step*cards.length}px`
        );


        p=0;

        scrollTo(0,0);


        cards.forEach((c,i)=>{


            sizes[i]={

                w:c.offsetWidth,

                h:c.offsetHeight
            };


            c.inert=true;
        });


    }else{


        hero.classList.remove('off');


        hero.inert=false;


        hero.removeAttribute('style');


        cards.forEach(c=>{


            c.inert=false;


            c.classList.remove(

                'active',

                'visible',

                'interactive'
            );


            c.removeAttribute('style');
        });
    }
}


// ==========================================
// NAVIGATION
// ==========================================

function jump(i) {


    scrollTo({

        top:i<0

            ?0

            :(i+1)*step,


        behavior:reduced

            ?'auto'

            :'smooth'
    });
}


document.querySelectorAll('a[href^="#"]')

    .forEach(a=>{


        a.addEventListener('click',e=>{


            if(!immersive)return;


            const id=a

                .getAttribute('href')

                .slice(1);


            const i=cards.findIndex(

                c=>c.id===id
            );


            if(i>=0||id==='home') {


                e.preventDefault();


                jump(i);
            }
        });
    });


mode.addEventListener('click',()=>{


    const i=active;

    const wasIntro=p<ARRIVAL;


    if(immersive) {


        setMode(false);


        (

            wasIntro

                ?hero

                :cards[i]

        ).scrollIntoView();


    }else{


        setMode(true);


        if(!wasIntro) {


            p=i+1;


            scrollTo(0,p*step);
        }
    }
});


addEventListener('resize',resize);


// ==========================================
// INTERACTIVE SQL DEMONSTRATION
// ==========================================

$('#customer').addEventListener(

    'change',

    e=>{


        const v=e.target.value;


        $('#query').textContent=

            `SELECT * FROM Orders\nWHERE CustomerID = ${v};`;


        $('#result').textContent=

            `Matching orders: ${v==='1'?'101, 102':'103'}`;
    }
);


// ==========================================
// AUTOMATIC PORTRAIT FILE DETECTION
// ==========================================

const photo=$('#intro-portrait img');


if(photo) {


    const names=[

        './profile.JPG',

        './profile.jpg',

        './profile.jpeg',

        './profile.png'
    ];


    let i=0;


    const retry=()=>{


        i++;


        if(i<names.length) {


            photo.src=names[i];


        }else{


            $('#intro-portrait').hidden=true;


            console.warn(

                'Profile photo missing.'
            );
        }
    };


    photo.addEventListener(

        'error',

        retry
    );


    if(

        photo.complete

        &&

        !photo.naturalWidth

    ) {

        retry();
    }
}


// ==========================================
// 9. MAIN CINEMATIC RENDERING LOOP
// ==========================================

function render(now) {


    requestAnimationFrame(render);


    const dt=clamp(

        (now-last)/1000,

        0,

        .08
    );


    last=now;


    if(

        !immersive

        ||

        document.hidden

    )return;


    const t=now/1000;


    const target=clamp(

        scrollY/step,

        0,

        cards.length
    );


    // Smooth camera acceleration and stopping

    p=mix(

        p,

        target,

        1-Math.exp(-dt*8)
    );


    if(Math.abs(p-target)<.0005) {


        p=target;
    }


    // ======================================
    // CAMERA PATH
    // ======================================

    const ch=clamp(

        p-1,

        0,

        cards.length-1
    );


    const approach=smooth(

        0,

        ARRIVAL,

        p
    );


    // Counter-clockwise rotation

    const a=

        mix(-.26,0,approach)

        +

        ch*ANGLE;


    // Approach the tower first.

    const r=mix(

        29.5,

        RADIUS,

        approach
    );


    // Then gradually descend.

    const y=

        mix(.3,TOP,approach)

        -

        ch*SPACING;


    eye=polar(r,y,a);


    // The core always remains centered.

    vp=matrix(

        perspective(

            FOV,

            W/H,

            .1,

            120
        ),

        lookAt(

            eye,

            [0,y,0]
        )
    );


    // ======================================
    // INTRO TRANSITION
    // ======================================

    hero.style.setProperty(

        '--portrait-fade',

        1-smooth(0,.12,p)
    );


    hero.style.setProperty(

        '--portrait-scale',

        1-.055*smooth(0,.12,p)
    );


    hero.style.setProperty(

        '--hero',

        1-smooth(.035,.53,p)
    );


    hero.classList.toggle(

        'off',

        p>=.53
    );


    hero.inert=p>=.53;


    // ======================================
    // UPDATE PANELS AND ENGINEERING LABELS
    // ======================================

    updateCards(ch,a,dt);


    updateLabels(a);


    updateWakes(t);


    $('#chapter').textContent=

        p<ARRIVAL

            ?'00 / 09'

            :`${String(active+1).padStart(2,'0')} / 09`;


    $('#progress').style.width=

        `${p/cards.length*100}%`;


    const phase=$('#phase-label');


    if(phase) {


        phase.textContent=

            p<ARRIVAL

                ?'APPROACH THE CORE ↓'

                :'SCROLL TO EXPLORE ↓';
    }


    // ======================================
    // RENDER ATMOSPHERIC BACKGROUND
    // ======================================

    gl.disable(gl.DEPTH_TEST);

    gl.disable(gl.BLEND);

    gl.depthMask(true);


    gl.clear(

        gl.COLOR_BUFFER_BIT

        |

        gl.DEPTH_BUFFER_BIT
    );


    gl.useProgram(bgProgram);


    gl.bindVertexArray(null);


    gl.uniform1f(

        U(bgProgram,'time'),

        t
    );


    gl.drawArrays(

        gl.TRIANGLES,

        0,

        3
    );


    // ======================================
    // RENDER THE DATA CORE
    // ======================================

    gl.enable(gl.DEPTH_TEST);


    gl.useProgram(meshProgram);


    gl.uniformMatrix4fv(

        U(meshProgram,'vp'),

        false,

        vp
    );


    gl.uniform3fv(

        U(meshProgram,'eye'),

        eye
    );


    for(const m of meshes) {


        gl.bindVertexArray(m.vao);


        gl.drawArraysInstanced(

            gl.TRIANGLES,

            0,

            m.vertices,

            m.count
        );
    }


    // ======================================
    // RENDER PHYSICAL OSI NAMEPLATES
    // ======================================

    gl.useProgram(signProgram);


    gl.uniformMatrix4fv(

        U(signProgram,'vp'),

        false,

        vp
    );


    gl.activeTexture(gl.TEXTURE0);


    gl.bindTexture(

        gl.TEXTURE_2D,

        signs.texture
    );


    gl.uniform1i(

        U(signProgram,'atlas'),

        0
    );


    gl.bindVertexArray(signs.vao);


    gl.enable(gl.CULL_FACE);


    gl.drawArrays(

        gl.TRIANGLES,

        0,

        signs.count
    );


    gl.disable(gl.CULL_FACE);


    // ======================================
    // RENDER INTERACTIVE PARTICLES
    // ======================================

    gl.useProgram(pointProgram);


    gl.uniformMatrix4fv(

        U(pointProgram,'vp'),

        false,

        vp
    );


    gl.uniform1f(

        U(pointProgram,'time'),

        t
    );


    gl.uniform1f(

        U(pointProgram,'dpr'),

        dpr
    );


    gl.uniform1f(

        U(pointProgram,'aspect'),

        W/H
    );


    gl.uniform4fv(

        U(pointProgram,'wakes[0]'),

        wakeData
    );


    gl.enable(gl.BLEND);


    gl.blendFunc(

        gl.SRC_ALPHA,

        gl.ONE_MINUS_SRC_ALPHA
    );


    gl.depthMask(false);


    const burst=

        smooth(.1,.38,p)

        *

        (1-smooth(.4,ARRIVAL,p));


    for(const b of particles) {


        gl.uniform1f(

            U(pointProgram,'flow'),

            b.flow?1:0
        );


        gl.uniform1f(

            U(pointProgram,'burst'),

            b.cloud?burst:0
        );


        gl.uniform1f(

            U(pointProgram,'alpha'),

            b.cloud?burst:.85
        );


        gl.bindVertexArray(b.vao);


        gl.drawArrays(

            gl.POINTS,

            0,

            b.count
        );
    }


    gl.depthMask(true);


    gl.disable(gl.BLEND);


    // ======================================
    // RENDER SMOKE AND CURSOR EFFECTS
    // ======================================

    drawEffects(t,dt);
}


// ==========================================
// 10. INITIALIZATION
// ==========================================

const paint=()=>new Promise(

    resolve=>requestAnimationFrame(

        ()=>requestAnimationFrame(resolve)
    )
);


async function init() {


    // Classic mode for mobile and accessibility.

    if(reduced||W<900)return;


    // Prevent broken 3D layouts
    // when the stylesheet is missing.

    if(

        !getComputedStyle(document.body)

            .getPropertyValue('--ink')

            .trim()

    ) {


        console.error(

            'style.css is not loaded. Check the filename and HTML link.'
        );


        return;
    }


    loader.hidden=false;


    $('#percent').textContent='10%';


    await paint();


    try{


        gl=canvas.getContext(

            'webgl2',

            {

                antialias:true,

                alpha:false,

                powerPreference:'high-performance'
            }
        );


        if(!gl) {


            throw Error(

                'WebGL 2 unavailable'
            );
        }


        gl.clearColor(

            .015,

            .019,

            .03,

            1
        );


        // Compile graphics programs

        meshProgram=program(VS,FS);

        pointProgram=program(PVS,PFS);

        bgProgram=program(BVS,BFS);

        signProgram=program(SVS,SFS);


        $('#percent').textContent='40%';


        await paint();


        // Generate high-detail tower

        buildCore();


        meshes=[

            uploadMesh(

                lathe(ringProfile,80),

                groups.ring
            ),

            uploadMesh(

                lathe(discProfile,64),

                groups.disc
            ),

            uploadMesh(

                lathe(pipeProfile,10),

                groups.pipe
            ),

            uploadMesh(

                cube(),

                groups.box
            )
        ];


        // Create physical 3D engineering labels

        signs=createSigns();


        $('#percent').textContent='75%';


        await paint();


        // Generate all particle systems

        particles=[

            makeParticles(10500),

            makeParticles(2000,true),

            makeParticles(320,false,true)
        ];


        ready=true;


        resize();


        setMode(true);


        mode.hidden=false;


        last=performance.now();


        boot=last/1000;


        $('#percent').textContent='100%';


        requestAnimationFrame(render);


        await paint();


        loader.style.opacity='0';


        setTimeout(

            ()=>loader.hidden=true,

            650
        );


    }catch(e){


        console.error(

            '3D fallback:',

            e
        );


        ready=false;


        setMode(false);


        loader.hidden=true;


        mode.hidden=true;
    }
}


// ==========================================
// SAFE GRAPHICS FALLBACK
// ==========================================

canvas.addEventListener(

    'webglcontextlost',

    e=>{


        e.preventDefault();


        ready=false;


        setMode(false);


        mode.hidden=true;


        loader.hidden=true;
    }
);


// ==========================================
// START THE EXPERIENCE
// ==========================================

init();
