// Runs inside headless Chrome. Each image is the mean of many renders with the lamp, the sky lamp and the
// pixel offset jittered: that gives true soft shadows, ambient occlusion and anti-aliasing at once.
import * as THREE from 'three';
import { toCreasedNormals } from 'three/addons/utils/BufferGeometryUtils.js';

const V = (a) => new THREE.Vector3(...a), rad = (d) => d * Math.PI / 180;
const renderer = new THREE.WebGLRenderer({ antialias: false, preserveDrawingBuffer: true });
renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFShadowMap;
renderer.toneMapping = THREE.NoToneMapping;
renderer.outputColorSpace = THREE.LinearSRGBColorSpace;
document.body.append(renderer.domElement);

// studio: dark-ish room with big soft boxes, seen only in reflections
function studio() {
  const s = new THREE.Scene();
  s.add(new THREE.Mesh(new THREE.BoxGeometry(20, 20, 20), new THREE.MeshBasicMaterial({ color: 0x8d9096, side: THREE.BackSide })));
  const panel = (w, h, at, v) => { const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshBasicMaterial({ color: new THREE.Color(v, v, v), side: THREE.DoubleSide })); m.position.set(...at); m.lookAt(0, 0, 0); s.add(m); };
  panel(10, 4, [0, 8, -6.5], 4.5); panel(7, 7, [0, 9.8, 0], 1.0); panel(4, 9, [-9, 3, 4], 4); panel(3, 8, [9, 2, 2], 2.5); panel(12, 2, [0, 4, -9], 3);
  s.rotation.x = Math.PI / 2;           // three's rooms are y-up, parts are z-up
  const g = new THREE.Scene(); g.add(s); return g;
}
const scene = new THREE.Scene();
scene.environment = new THREE.PMREMGenerator(renderer).fromScene(studio(), 0.03).texture;

const defs = await (await fetch('/parts.json')).json();
const P = {};
for (const [n, d] of Object.entries(defs)) {
  let g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(await (await fetch('/geo/' + encodeURIComponent(n))).arrayBuffer()), 3));
  g = toCreasedNormals(g, rad(32)); g.computeBoundingBox();
  const op = d.opacity ?? 1;
  const mat = new THREE.MeshPhysicalMaterial({ color: d.color, roughness: d.roughness ?? 0.38, metalness: d.metalness ?? 0, clearcoat: d.clearcoat ?? 0.55, clearcoatRoughness: 0.18,
    transparent: op < 1, opacity: op, depthWrite: op >= 1, side: op < 1 ? THREE.DoubleSide : THREE.FrontSide, shadowSide: THREE.DoubleSide });
  const m = new THREE.Mesh(g, mat); m.castShadow = op > 0.5; m.receiveShadow = true; m.matrixAutoUpdate = false;
  const e = new THREE.LineSegments(new THREE.EdgesGeometry(g, 32), new THREE.LineBasicMaterial({ color: 0x000000, transparent: true, opacity: 0.35 }));
  e.visible = false; m.add(e); scene.add(m); P[n] = { m, e };
}

function mat4(p) {                       // same meaning as check.py
  const M = new THREE.Matrix4(); if (!p) return M;
  if (Array.isArray(p)) return M.set(...p.flat());
  const R = new THREE.Matrix4().makeRotationAxis(V(p.axis ?? [0, 0, 1]).normalize(), rad(p.rz ?? p.angle ?? 0)), c = p.about ?? [0, 0, 0];
  return M.makeTranslation(...(p.t ?? [0, 0, 0])).multiply(new THREE.Matrix4().makeTranslation(...c)).multiply(R).multiply(new THREE.Matrix4().makeTranslation(...c.map(x => -x)));
}
function between(a, b, f) {
  if (f <= 0) return mat4(a); if (f >= 1) return mat4(b);
  if (!Array.isArray(a) && !Array.isArray(b)) {
    const A = a ?? {}, B = b ?? {}, ga = A.rz ?? A.angle ?? 0, gb = B.rz ?? B.angle ?? 0, src = gb ? B : A;
    const same = !ga || !gb || JSON.stringify([A.about, A.axis]) === JSON.stringify([B.about, B.axis]);
    if (same) { const t = A.t ?? [0, 0, 0], u = B.t ?? [0, 0, 0]; return mat4({ t: t.map((x, i) => x + f * (u[i] - x)), angle: ga + f * (gb - ga), axis: src.axis, about: src.about }); }
  }
  const d = [a, b].map(x => { const o = [new THREE.Vector3(), new THREE.Quaternion(), new THREE.Vector3()]; mat4(x).decompose(...o); return o; });
  return new THREE.Matrix4().compose(d[0][0].lerp(d[1][0], f), d[0][1].slerp(d[1][1], f), new THREE.Vector3(1, 1, 1));
}

const key = new THREE.DirectionalLight(0xfff4e6, 1), sky = new THREE.DirectionalLight(0xeaf1ff, 1);
for (const l of [key, sky]) { l.castShadow = true; l.shadow.mapSize.set(1024, 1024); l.shadow.radius = 1; scene.add(l, l.target); }
const ground = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.ShadowMaterial({ color: 0x0b1020, opacity: 0.62 }));
ground.receiveShadow = true; scene.add(ground);

const quad = new THREE.Mesh(new THREE.PlaneGeometry(2, 2)); quad.frustumCulled = false;
const qs = new THREE.Scene(); qs.add(quad); const qc = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1);
const vs = 'varying vec2 u; void main(){u=uv; gl_Position=vec4(position.xy,0.,1.);}';
const addM = new THREE.ShaderMaterial({ uniforms: { t: { value: null }, w: { value: 1 } }, vertexShader: vs, depthTest: false, depthWrite: false, transparent: true,
  blending: THREE.CustomBlending, blendSrc: THREE.OneFactor, blendDst: THREE.OneFactor, blendSrcAlpha: THREE.OneFactor, blendDstAlpha: THREE.OneFactor,
  fragmentShader: 'uniform sampler2D t; uniform float w; varying vec2 u; void main(){gl_FragColor=texture2D(t,u)*w;}' });
// final: premultiplied colour over a soft radial backdrop, filmic shoulder on the object, sRGB
const outM = new THREE.ShaderMaterial({ uniforms: { t: { value: null }, a: { value: new THREE.Color() }, b: { value: new THREE.Color() }, ex: { value: 1 }, asp: { value: 1 } }, vertexShader: vs, depthTest: false,
  fragmentShader: `uniform sampler2D t; uniform vec3 a,b; uniform float ex,asp; varying vec2 u;
  vec3 tone(vec3 x){ x*=ex; vec3 k=max(x-.72,0.); return min(x,vec3(.72))+.28*(1.-exp(-k/.28)); }
  vec3 srgb(vec3 c){ return mix(12.92*c, 1.055*pow(max(c,vec3(1e-5)),vec3(1./2.4))-.055, step(.0031308,c)); }
  void main(){ vec4 c=texture2D(t,u); vec2 d=(u-vec2(.5,.56))*vec2(asp,1.); vec3 bg=mix(a,b,smoothstep(.1,1.05,length(d)));
    float n=fract(sin(dot(gl_FragCoord.xy,vec2(12.9898,78.233)))*43758.5453)/255.-.5/255.;
    vec3 o=c.a>0.001?tone(c.rgb/c.a)*c.a:vec3(0.); gl_FragColor=vec4(srgb(o+bg*(1.-c.a))+n,1.); }` });

const halton = (i, b) => { let f = 1, r = 0; for (i++; i > 0; i = Math.floor(i / b)) { f /= b; r += f * (i % b); } return r; };
const boxOf = (poses, names) => { const B = new THREE.Box3(); for (const n of names) B.union(P[n].m.geometry.boundingBox.clone().applyMatrix4(mat4(poses[n]))); return B; };

window.shoot = async (o) => {
  const [W, H] = o.size, N = Math.max(1, o.samples), cam = o.camera ?? {}, hide = new Set(o.hide ?? []);
  for (const n of hide) if (!P[n]) throw new Error(`hide: unknown part ${n}`);
  const names = Object.keys(P).filter(n => !hide.has(n) && !defs[n].hidden); if (!names.length) throw new Error('every part is hidden');
  for (const n in P) { P[n].m.visible = names.includes(n); P[n].e.visible = !!o.edges; P[n].m.matrix.copy(between(o.from[n], o.to[n], o.f)); P[n].m.matrixWorldNeedsUpdate = true; }
  const fits = o.fitAll ?? [o.from], all = new THREE.Box3(); for (const p of fits) all.union(boxOf(p, names));
  const C = cam.target ? V(cam.target) : all.getCenter(new THREE.Vector3()), R = all.getSize(new THREE.Vector3()).length() / 2;
  // camera fitted to the real corners, not to a sphere
  const az = rad(cam.azimuth ?? -35), el = rad(Math.min(89.9, cam.elevation ?? 38)), fov = cam.fov ?? 24, dir = new THREE.Vector3(Math.sin(az) * Math.cos(el), -Math.cos(az) * Math.cos(el), Math.sin(el));
  const camera = new THREE.PerspectiveCamera(fov, W / H, 1, 1e5); camera.up.set(0, 0, 1);
  const pts = []; for (const p of fits) for (const n of names) { const b = P[n].m.geometry.boundingBox, M = mat4(p[n]); for (let i = 0; i < 8; i++) pts.push(new THREE.Vector3(i & 1 ? b.max.x : b.min.x, i & 2 ? b.max.y : b.min.y, i & 4 ? b.max.z : b.min.z).applyMatrix4(M)); }
  camera.position.copy(C).add(dir); camera.lookAt(C); camera.updateMatrixWorld();
  const X = new THREE.Vector3().setFromMatrixColumn(camera.matrixWorld, 0), Y = new THREE.Vector3().setFromMatrixColumn(camera.matrixWorld, 1), ty = Math.tan(rad(fov / 2)) * 0.84, tx = ty * W / H;
  let D = 0;
  for (let it = 0; it < 4; it++) {       // centre the picture, then find the distance that just fits it
    D = 0; for (const p of pts) { const q = p.clone().sub(C); D = Math.max(D, q.dot(dir) + Math.max(Math.abs(q.dot(X)) / tx, Math.abs(q.dot(Y)) / ty)); }
    if (cam.target) break;
    const lo = [1e9, 1e9], hi = [-1e9, -1e9];
    for (const p of pts) { const q = p.clone().sub(C), w = D - q.dot(dir); [q.dot(X) / w, q.dot(Y) / w].forEach((v, k) => { lo[k] = Math.min(lo[k], v); hi[k] = Math.max(hi[k], v); }); }
    C.addScaledVector(X, (lo[0] + hi[0]) / 2 * D).addScaledVector(Y, (lo[1] + hi[1]) / 2 * D);
  }
  D /= cam.zoom ?? 1; camera.position.copy(C).addScaledVector(dir, D); camera.near = Math.max(0.5, D - 4 * R); camera.far = D + 30 * R; camera.updateProjectionMatrix();
  const floor = o.ground === false ? null : (o.floor ?? all.min.z);
  ground.visible = floor !== null && el > 0; ground.scale.set(R * 14, R * 14, 1); ground.position.set(C.x, C.y, (floor ?? 0) - 0.02);
  for (const l of [key, sky]) { const s = l.shadow.camera; s.left = s.bottom = -R * 1.9; s.right = s.top = R * 1.9; s.near = R; s.far = R * 9; s.updateProjectionMatrix(); l.target.position.copy(all.getCenter(new THREE.Vector3())); l.target.updateMatrixWorld(); l.shadow.normalBias = R * 0.0016; l.shadow.bias = -0.0004; }
  key.intensity = 1.75; sky.intensity = 1.15; scene.environmentIntensity = 0.5;

  renderer.setPixelRatio(1); renderer.setSize(W, H, false); renderer.setClearColor(0, 0); renderer.autoClear = true;
  const half = { type: THREE.HalfFloatType, minFilter: THREE.NearestFilter, magFilter: THREE.NearestFilter };
  const one = new THREE.WebGLRenderTarget(W, H, { ...half, samples: N < 24 ? 4 : 0 }), sum = new THREE.WebGLRenderTarget(W, H, { ...half, type: THREE.FloatType, depthBuffer: false });
  renderer.setRenderTarget(sum); renderer.clear();
  const ka = az + rad(-48), Q = all.getCenter(new THREE.Vector3());
  for (let i = 0; i < N; i++) {
    const a = halton(i, 2), b = halton(i, 3), c = halton(i, 5), d = halton(i, 7), r = Math.sqrt(a) * 0.3, th = b * 2 * Math.PI;
    const kd = new THREE.Vector3(Math.sin(ka) * 0.75 + r * Math.cos(th), -Math.cos(ka) * 0.75 + r * Math.sin(th), 1.05).normalize();
    key.position.copy(Q).addScaledVector(kd, R * 5);
    const sr = Math.sqrt(c) * 0.97, sp = d * 2 * Math.PI;               // cosine-weighted dome
    sky.position.copy(Q).add(new THREE.Vector3(sr * Math.cos(sp), sr * Math.sin(sp), Math.sqrt(1 - sr * sr)).multiplyScalar(R * 5));
    camera.setViewOffset(W, H, halton(i, 11) - 0.5, halton(i, 13) - 0.5, W, H);
    renderer.setRenderTarget(one); renderer.autoClear = true; renderer.render(scene, camera);
    addM.uniforms.t.value = one.texture; addM.uniforms.w.value = 1 / N; quad.material = addM;
    renderer.setRenderTarget(sum); renderer.autoClear = false; renderer.render(qs, qc);
    if (i % 8 === 7) await new Promise(k => setTimeout(k));
  }
  const bg = [o.background ?? ['#fbfaf7', '#cfd3da']].flat();
  outM.uniforms.t.value = sum.texture; outM.uniforms.a.value.set(bg[0]); outM.uniforms.b.value.set(bg[1] ?? bg[0]); outM.uniforms.ex.value = o.exposure ?? 1; outM.uniforms.asp.value = W / H;
  quad.material = outM; renderer.setRenderTarget(null); renderer.render(qs, qc);
  const url = renderer.domElement.toDataURL('image/png'); one.dispose(); sum.dispose();
  if (renderer.getContext().getError()) throw new Error('WebGL error while rendering');
  return url;
};
window.ready = true;
