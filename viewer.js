// Orthographic Z-up preview. All camera and lighting changes are display-only.
(() => {
  "use strict";
  const {bounds, normal, dot, sub, cross} = PuzzleGeometry;
  const clamp = (x,a,b) => Math.max(a,Math.min(b,x));
  const rgb = hex => [1,3,5].map(i=>parseInt(hex.slice(i,i+2),16)/255);

  // Fit a sphere once. Projected width changes on orbit, magnification does not.
  function measure(points) {
    const {lo,size}=bounds(points), center=lo.map((x,i)=>x+size[i]/2);
    let radius=0;
    for (const [x,y,z] of points)
      radius=Math.max(radius,(x-center[0])**2+(y-center[1])**2+(z-center[2])**2);
    return {center,span:2*Math.sqrt(radius),floor:lo[2]};
  }
  // The walkthrough supplies fresh world-space arrays even for pieces that
  // stayed put. Reuse their projected mesh when the camera frame is fixed.
  function samePoints(a,b) {
    if (a===b) return true;
    if (a.length!==b.length) return false;
    for (let i=0;i<a.length;i++)
      if (a[i][0]!==b[i][0] || a[i][1]!==b[i][1] || a[i][2]!==b[i][2]) return false;
    return true;
  }
  function scene(parts,frame=measure(parts.flatMap(p=>p.v)),previous) {
    const {center,span,floor}=frame;
    return {
      frame,floor:(floor-center[2])/span,
      meshes: parts.map(({v,f,color},i)=>{
        const old=previous?.frame===frame && previous.meshes[i];
        if (old && old.f===f && samePoints(old.points,v))
          return old.tint===color ? old : {...old,tint:color,color:rgb(color)};
        return {points:v,f,tint:color,color:rgb(color),
          v:v.map(p=>[(p[0]-center[0])/span,(p[1]-center[1])/span,(p[2]-center[2])/span]),
          normals:f.map(face=>normal(v[face[0]],v[face[1]],v[face[2]]))};
      })
    };
  }

  // Hide triangulation seams. At genuine corners, keep a signed edge mask
  // for a narrow highlight on convex edges and occlusion in inside corners.
  // These signs are invariant under rigid motion. Identical copies share f.
  const masks=new WeakMap();
  function creases({v,f,normals}) {
    if (masks.has(f)) return masks.get(f);
    const edges=new Map();
    f.forEach((face,i)=>face.forEach((a,k)=>{
      edges.set(a*v.length+face[(k+1)%3],normals[i]);
    }));
    const mask=f.map((face,i)=>face.map((_,k)=>{
      const n=normals[i], a=face[(k+1)%3], b=face[(k+2)%3], m=edges.get(b*v.length+a);
      if (!m || dot(n,m)>0.92) return 0;
      return Math.sign(dot(cross(n,m),sub(v[b],v[a])));
    }));
    masks.set(f,mask);
    return mask;
  }
  // The static corner and edge attributes stay in the stream throughout a
  // walkthrough. Only moving or recolored ranges need a GPU upload.
  const stride=15;
  function attributes(data,j,mesh,initialize) {
    const {v,f,color,normals}=mesh;
    const edges=initialize && creases(mesh);
    for (let i=0;i<f.length;i++) {
      const face=f[i], n=normals[i];
      for (let k=0;k<3;k++,j+=stride) {
        const p=v[face[k]];
        data[j]=p[0]; data[j+1]=p[1]; data[j+2]=p[2];
        data[j+3]=n[0]; data[j+4]=n[1]; data[j+5]=n[2];
        data[j+6]=color[0]; data[j+7]=color[1]; data[j+8]=color[2];
        if (initialize) {
          data[j+9+k]=1;
          data[j+12]=edges[i][0]; data[j+13]=edges[i][1]; data[j+14]=edges[i][2];
        }
      }
    }
  }

  const vertex=`#version 300 es
    layout(location=0) in vec3 position;
    layout(location=1) in vec3 faceNormal;
    layout(location=2) in vec3 tint;
    layout(location=3) in vec3 corner;
    layout(location=4) in vec3 edge;
    uniform vec3 right, up, eye;
    uniform vec2 offset;
    uniform int pass;
    out vec3 p, n, color, bary, crease;
    void main() {
      p=position;
      n=faceNormal;
      color=tint;
      bary=corner;
      crease=edge;
      if (pass==0) {
        gl_Position=vec4(lightSpace(p)*1.4,1.);
      } else {
        gl_Position=vec4(vec2(dot(p,right),dot(p,up))+offset,-dot(p,eye),1.);
      }
    }`;
  const fragment=`#version 300 es
    precision highp float;
    precision highp int;
    in vec3 p, n, color, bary, crease;
    uniform vec3 eye;
    uniform int pass;
    uniform float pixel;
    uniform highp sampler2D depthMap;
    out vec4 result;

    // The shadow texture stores height along an oblique parallel light ray.
    // Test offsets against the receiver's tangent plane to avoid self-shadow.
    float shadow(float noise) {
      vec3 uv=.5+.7*lightSpace(p);
      vec2 dir=vec2(cos(noise),sin(noise));
      float blocked=0.;
      float radius=pass==1?.022:.011;
      for (int i=0;i<24;i++) {
        float r=radius*(float(i)+.5)/24.;
        vec2 delta=r*dir;
        float h=(uv.z-texture(depthMap,uv.xy+.7*delta).r)/.7;
        float above=dot(n,vec3(delta+ray*h,h));
        blocked+=smoothstep(.0004,.002,above)*step(0.,h);
        dir=mat2(-.73737,.67549,-.67549,-.73737)*dir;
      }
      return blocked/24.;
    }

    void main() {
      if (pass==0) { result=vec4(0.); return; }
      float noise=fract(dot(gl_FragCoord.xy,vec2(.7548777,.5698403)));
      float shade=shadow(noise*6.2831853);
      if (pass==1) {
        result=vec4(.075,.11,.14,.28*shade*smoothstep(0.,.33,eye.z));
        return;
      }
      vec3 light=normalize(vec3(ray,1.)-.65*p);
      float diffuse=max(0.,dot(n,light));
      float fill=max(0.,dot(n,normalize(vec3(.9,-.2,.45))));
      float facing=max(0.,dot(n,eye));
      float spec=pow(max(0.,dot(n,normalize(light+eye))),24.);
      float rim=pow(1.-facing,3.);
      vec3 value=color*(.53+.10*n.z+.36*diffuse+.13*fill)+.095*spec+.075*rim;
      vec3 width=max(fwidth(bary),vec3(.00001))*pixel;
      vec3 line=1.-smoothstep(vec3(0.),width*1.3,bary);
      float bevel=clamp(dot(crease,line),-1.,1.);
      value+=bevel*(.09+.065*diffuse);
      value*=1.-shade*(.16+.23*diffuse);
      result=vec4(value+(noise-.5)*.012,1.);
    }`;
  const common=`
    const vec2 ray=vec2(-.36,-.30);
    vec3 lightSpace(vec3 q) { return vec3(q.xy-q.z*ray,-q.z); }
  `;
  function gpu(gl) {
    const program=gl.createProgram();
    for (const [type,source] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
      const shader=gl.createShader(type);
      gl.shaderSource(shader,source.replace("uniform int pass;",common+"uniform int pass;"));
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader,gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
      gl.attachShader(program,shader);
      gl.deleteShader(shader);
    }
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program,gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
    gl.useProgram(program);
    const u={};
    for (const key of ["right","up","eye","offset","pass","pixel"]) u[key]=gl.getUniformLocation(program,key);
    const buffer=gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
    for (let i=0;i<5;i++) {
      gl.enableVertexAttribArray(i);
      gl.vertexAttribPointer(i,3,gl.FLOAT,false,stride*4,i*12);
    }
    const map=gl.createTexture(), fb=gl.createFramebuffer(), res=1024;
    gl.bindTexture(gl.TEXTURE_2D,map);
    gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,res,res);
    for (const key of [gl.TEXTURE_MIN_FILTER,gl.TEXTURE_MAG_FILTER])
      gl.texParameteri(gl.TEXTURE_2D,key,gl.NEAREST);
    for (const key of [gl.TEXTURE_WRAP_S,gl.TEXTURE_WRAP_T])
      gl.texParameteri(gl.TEXTURE_2D,key,gl.CLAMP_TO_EDGE);
    gl.bindFramebuffer(gl.FRAMEBUFFER,fb);
    gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,map,0);
    gl.drawBuffers([gl.NONE]);
    gl.readBuffer(gl.NONE);
    gl.bindFramebuffer(gl.FRAMEBUFFER,null);
    gl.enable(gl.DEPTH_TEST);
    gl.enable(gl.CULL_FACE);

    let previous, count, data;
    return (model,{right,up,eye,offset,pixel,w,h})=>{
      if (previous!==model) {
        const meshes=model.meshes;
        const initialize=previous?.meshes.length!==meshes.length ||
          previous.floor!==model.floor || meshes.some((m,i)=>previous.meshes[i].f!==m.f);
        if (initialize) {
          count=meshes.reduce((sum,m)=>sum+m.f.length*3,0);
          data=new Float32Array((count+6)*stride);
          [[-1,-1],[1,-1],[1,1],[-1,-1],[1,1],[-1,1]].forEach(([x,y],i)=>
            data.set([x,y,model.floor,0,0,1],(count+i)*stride));
        }
        let start=0;
        meshes.forEach((mesh,i)=>{
          const end=start+mesh.f.length*3*stride;
          if (initialize || previous.meshes[i]!==mesh) {
            attributes(data,start,mesh,initialize);
            if (!initialize) gl.bufferSubData(gl.ARRAY_BUFFER,4*start,data.subarray(start,end));
          }
          start=end;
        });
        if (initialize) gl.bufferData(gl.ARRAY_BUFFER,data,gl.DYNAMIC_DRAW);
        // Render the static shadow once per change of geometry.
        gl.bindTexture(gl.TEXTURE_2D,null);
        gl.bindFramebuffer(gl.FRAMEBUFFER,fb);
        gl.viewport(0,0,res,res);
        gl.clear(gl.DEPTH_BUFFER_BIT);
        gl.uniform1i(u.pass,0);
        gl.drawArrays(gl.TRIANGLES,0,count);
        gl.bindFramebuffer(gl.FRAMEBUFFER,null);
        gl.bindTexture(gl.TEXTURE_2D,map);
        previous=model;
      }
      gl.viewport(0,0,w,h);
      gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      gl.uniform3fv(u.right,right);
      gl.uniform3fv(u.up,up);
      gl.uniform3fv(u.eye,eye);
      gl.uniform2fv(u.offset,offset);
      gl.uniform1f(u.pixel,pixel);
      gl.uniform1i(u.pass,2);
      gl.drawArrays(gl.TRIANGLES,0,count);
      if (eye[2]>0) {
        gl.uniform1i(u.pass,1);
        gl.drawArrays(gl.TRIANGLES,count,6);
      }
    };
  }

  // CPU fallback for browsers without WebGL 2. Keeping a depth buffer here
  // matters for overlapping discs, slots and interlocking pieces.
  function software(canvas) {
    const ctx=canvas.getContext("2d");
    const layer=document.createElement("canvas"), paint=layer.getContext("2d");
    let frame, depth;
    return ({meshes},{right,up,eye,offset,pixel,w,h})=>{
      if (!frame || layer.width!==w || layer.height!==h) {
        layer.width=w;
        layer.height=h;
        frame=paint.createImageData(w,h);
        depth=new Float32Array(w*h);
      }
      depth.fill(-Infinity);
      frame.data.fill(0);
      for (const {v,f,normals,color} of meshes) {
        const points=v.map(p=>[(dot(p,right)+offset[0]+1)*w/2,
          (1-dot(p,up)-offset[1])*h/2,dot(p,eye)]);
        f.forEach(([i,j,k],index)=>{
          const n=normals[index];
          if (dot(n,eye)<=0) return;
          const [ax,ay,az]=points[i], [bx,by,bz]=points[j], [cx,cy,cz]=points[k];
          const det=(by-cy)*(ax-cx)+(cx-bx)*(ay-cy);
          if (Math.abs(det)<1e-9) return;
          const x0=Math.max(0,Math.floor(Math.min(ax,bx,cx))), x1=Math.min(w,Math.ceil(Math.max(ax,bx,cx)));
          const y0=Math.max(0,Math.floor(Math.min(ay,by,cy))), y1=Math.min(h,Math.ceil(Math.max(ay,by,cy)));
          const light=.56+.10*n[2]+.37*Math.max(0,dot(n,[-.33,-.27,.9]))+.13*Math.max(0,n[0]);
          const [r,g,b]=color.map(x=>x*light*255);
          for (let y=y0;y<y1;y++) for (let x=x0;x<x1;x++) {
            const dx=x+.5-cx,dy=y+.5-cy;
            const a=((by-cy)*dx+(cx-bx)*dy)/det;
            const b1=((cy-ay)*dx+(ax-cx)*dy)/det;
            const c=1-a-b1;
            if (Math.min(a,b1,c)<-1e-7) continue;
            const z=a*az+b1*bz+c*cz, id=y*w+x;
            if (z<=depth[id]) continue;
            depth[id]=z;
            frame.data[4*id]=r;
            frame.data[4*id+1]=g;
            frame.data[4*id+2]=b;
            frame.data[4*id+3]=255;
          }
        });
      }
      paint.putImageData(frame,0,0);
      ctx.clearRect(0,0,w,h);
      ctx.shadowColor="rgba(22,38,51,.24)";
      ctx.shadowOffsetY=6*pixel;
      ctx.shadowBlur=12*pixel;
      ctx.drawImage(layer,0,0);
    };
  }

  class PuzzleViewer {
    constructor(canvas) {
      this.canvas=canvas;
      const gl=canvas.getContext("webgl2",{alpha:true,premultipliedAlpha:false,antialias:true});
      this.draw=gl?gpu(gl):software(canvas);
      canvas.addEventListener("webglcontextlost",e=>e.preventDefault());
      canvas.addEventListener("webglcontextrestored",()=>{
        this.draw=gpu(gl);
        this.request();
      });
      canvas.style.touchAction="none";
      const pointers=new Map();
      const distance=()=>{
        const [a,b]=pointers.values();
        return Math.hypot(a.clientX-b.clientX,a.clientY-b.clientY);
      };
      canvas.addEventListener("pointerdown",e=>{
        if (e.button!==0) return;
        pointers.set(e.pointerId,e);
        canvas.setPointerCapture(e.pointerId);
      });
      canvas.addEventListener("pointermove",e=>{
        const old=pointers.get(e.pointerId);
        if (!old) return;
        const d=pointers.size===2?distance():0;
        pointers.set(e.pointerId,e);
        if (pointers.size===1) {
          this.yaw-=(e.clientX-old.clientX)*.009;
          this.pitch=clamp(this.pitch+(e.clientY-old.clientY)*.009,-Math.PI/2,Math.PI/2);
          this.request();
        } else if (d>0) this.zoom(distance()/d);
      });
      for (const event of ["pointerup","pointercancel","lostpointercapture"])
        canvas.addEventListener(event,e=>pointers.delete(e.pointerId));
      canvas.addEventListener("wheel",e=>{
        e.preventDefault();
        this.zoom(Math.exp(-clamp(e.deltaY*(e.deltaMode?16:1),-250,250)*.0015));
      },{passive:false});
      canvas.addEventListener("dblclick",()=>this.reset());
      this.observer=new ResizeObserver(()=>this.request());
      this.observer.observe(canvas);
      this.reset();
    }
    static measure(points) { return measure(points); }
    set(parts,frame) { this.model=scene(parts,frame,this.model); this.request(); }
    reset() { this.yaw=.43; this.pitch=.99; this.factor=1; this.request(); }
    top() { this.yaw=0; this.pitch=Math.PI/2; this.request(); }
    bottom() { this.yaw=0; this.pitch=-Math.PI/2; this.request(); }
    zoom(factor) { this.factor=clamp(this.factor*factor,.35,6); this.request(); }
    request() {
      if (!this.pending) this.pending=requestAnimationFrame(()=>{
        this.pending=null;
        if (this.model) this.render();
      });
    }
    render() {
      const canvas=this.canvas, width=canvas.clientWidth, height=canvas.clientHeight;
      if (!width || !height) return;
      const pixel=Math.min(2,Math.max(1,devicePixelRatio),Math.sqrt(3000000/(width*height)));
      const w=Math.round(width*pixel), h=Math.round(height*pixel);
      if (canvas.width!==w) canvas.width=w;
      if (canvas.height!==h) canvas.height=h;
      const c=Math.cos(this.yaw),s=Math.sin(this.yaw);
      const a=Math.cos(this.pitch),b=Math.sin(this.pitch);
      const right=[c,s,0], up=[-s*b,c*b,a], eye=[s*a,-c*a,b];
      const scale=.92*this.factor*Math.min(w,h);
      const offset=[0,0];
      this.draw(this.model,{right:right.map(x=>2*x*scale/w),up:up.map(y=>2*y*scale/h),
        eye,offset,pixel,w,h});
    }
  }
  globalThis.PuzzleViewer=PuzzleViewer;
})();
