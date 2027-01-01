// A plain 3MF plate. Each mesh is already in its print pose, in millimetres.
(() => {
  "use strict";
  const types = '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">' +
    '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>' +
    '<Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/></Types>';
  const rels = '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">' +
    '<Relationship Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel" ' +
    'Target="/3D/3dmodel.model"/></Relationships>';

  function attribute(name) {
    if (typeof name !== "string" || /[\x00-\x1f\ud800-\udfff\ufffe\uffff]/u.test(name))
      throw Error("Invalid 3MF part name");
    return name.replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
  }

  function model(plate) {
    if (!plate.length) throw Error("Empty print plate");
    // Bound the XML before constructing strings or allocating the package.
    let budget=32*1024*1024-2048;
    for (const {v,f,name} of plate) {
      budget-=512+6*name.length+128*v.length+80*f.length;
      if (budget<0) throw Error("Plate too large for browser 3MF export");
      if (!v.length || !f.length ||
          v.some(p=>p.length!==3 || !p.every(Number.isFinite)) ||
          f.some(t=>t.length!==3 || t.some(i=>!Number.isInteger(i) || i<0 || i>=v.length)))
        throw Error("Invalid 3MF mesh");
    }
    const xml=['<model unit="millimeter" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02"><resources>'];
    plate.forEach(({name,v,f},i)=>{
      xml.push('<object id="'+(i+1)+'" name="'+attribute(name)+'" type="model"><mesh><vertices>');
      for (const [x,y,z] of v) xml.push('<vertex x="'+x+'" y="'+y+'" z="'+z+'"/>');
      xml.push('</vertices><triangles>');
      for (const [a,b,c] of f) xml.push('<triangle v1="'+a+'" v2="'+b+'" v3="'+c+'"/>');
      xml.push('</triangles></mesh></object>');
    });
    xml.push('</resources><build>');
    plate.forEach((_,i)=>xml.push('<item objectid="'+(i+1)+'"/>'));
    xml.push('</build></model>');
    return xml.join("");
  }

  const crcTable=Uint32Array.from({length:256},(_,x)=>{
    for (let i=0;i<8;i++) x=(x>>>1)^((x&1)?0xedb88320:0);
    return x;
  });
  function crc32(bytes) {
    let crc=0xffffffff;
    for (const b of bytes) crc=(crc>>>8)^crcTable[(crc^b)&255];
    return ~crc>>>0;
  }

  // Single-disk ZIP, stored entries, fixed timestamps, no extra fields.
  function zip(entries) {
    const encoder=new TextEncoder();
    const files=entries.map(([path,xml])=>{
      const name=encoder.encode(path), data=encoder.encode(xml);
      return {name,data,crc:crc32(data)};
    });
    const size=files.reduce((n,f)=>n+30+46+2*f.name.length+f.data.length,22);
    const bytes=new Uint8Array(size), view=new DataView(bytes.buffer);
    let pos=0;
    function u16(n) { view.setUint16(pos,n,true); pos+=2; }
    function u32(n) { view.setUint32(pos,n,true); pos+=4; }
    function put(data) { bytes.set(data,pos); pos+=data.length; }
    function header({name,data,crc}) {
      u16(10); u16(0); u16(0); // Version needed, flags, method
      u16(0); u16(0x21); // 1980-01-01 00:00
      u32(crc); u32(data.length); u32(data.length);
      u16(name.length); u16(0);
    }
    for (const file of files) {
      file.offset=pos;
      u32(0x04034b50); header(file); put(file.name); put(file.data);
    }
    const start=pos;
    for (const file of files) {
      u32(0x02014b50); u16(20); header(file);
      u16(0); u16(0); u16(0); u32(0); u32(file.offset); put(file.name);
    }
    const length=pos-start;
    u32(0x06054b50); u16(0); u16(0); u16(files.length); u16(files.length);
    u32(length); u32(start); u16(0);
    return bytes;
  }

  globalThis.puzzle3mf=plate=>zip([
    ["[Content_Types].xml",types], ["_rels/.rels",rels], ["3D/3dmodel.model",model(plate)]
  ]);
})();
