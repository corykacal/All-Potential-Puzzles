# Offline export contract

**One frozen puzzle description should produce the same parts in every format.** Offer a plain 3MF plate for slicing, binary STL for one selected part or the whole plate, and a separate JSON recipe for regeneration. This is a proposed interoperability profile. It specifies geometry and placement. Printer selection, support settings and toolpaths stay with the slicer.

## Freeze the recipe before meshing

Record the schema and generator versions, puzzle family, exact selected arrangement and rules, stable piece IDs and counts, units, dimensions, fit allowances, tessellation settings, handedness and print placements. Include any random seed and sampler version alongside the actual selections. Store the solution separately if revealing it would spoil play.

Use [UTF-8 JSON](https://www.rfc-editor.org/rfc/rfc8259.html) with a fixed key order, stable array order, decimal points, normalized zero and consistent line endings. Prefer integer micrometers for dimensions and convert to millimeters once. Reject nonfinite values, invalid ranges, duplicate IDs and unsupported versions. Locale, time, camera, hover state and download filename must have no effect. [RFC 8785](https://www.rfc-editor.org/rfc/rfc8785.html) defines a stricter canonical form if independent serializers must agree.

Derive both mesh formats from one indexed triangle set per physical part. Bake the print pose into the coordinates, with X right, Y back, Z up, each part resting at Z = 0 and separated on the plate. Reverse winding after a reflection. Fix vertex ordering, tessellation and rounding explicitly. For byte identity across browsers, avoid relying on identical last bits of trigonometric functions. Use fixed samples or store the rounded profile.

## Plain 3MF plate

Use the common mesh subset of the [3MF Core specifications](https://3mf.io/spec/). Package exactly these three entries in this order. XML is UTF-8. ZIP names have no initial slash. The relationship target has one. Keep the HTTP namespace identifiers literal. They require no network access.

| ZIP entry | Required content for this profile |
|---|---|
| `[Content_Types].xml` | Root `Types` in `http://schemas.openxmlformats.org/package/2006/content-types`. Two `Default` children with `Extension` and `ContentType`. Map `rels` to `application/vnd.openxmlformats-package.relationships+xml` and `model` to `application/vnd.ms-package.3dmanufacturing-3dmodel+xml`. |
| `_rels/.rels` | Root `Relationships` in `http://schemas.openxmlformats.org/package/2006/relationships`. One `Relationship` with `Id="rel0"`, `Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"` and `Target="/3D/3dmodel.model"`. |
| `3D/3dmodel.model` | Root `model` in `http://schemas.microsoft.com/3dmanufacturing/core/2015/02` with `unit="millimeter"`. Put `resources` before `build`. Each physical copy gets an `object` with a unique positive integer `id`, escaped `name`, `type="model"` and one `mesh`. Each copy has exactly one `item` in `build` referencing its `objectid`. |

Within each mesh, list `vertices` before `triangles`. Each `vertex` has `x y z`. Each `triangle` has `v1 v2 v3`, zero-based indices local to that object. Reuse indices across shared edges. Keep each array below 2³¹ entries. Omit extensions, external references, thumbnails and vendor configuration. See the [OPC example](https://www.ecma-international.org/wp-content/uploads/Office-Open-XML-White-Paper.pdf#page=13) and [3MF Core §§2–4 and Appendix C](https://github.com/3MFConsortium/spec_core/blob/master/3MF%20Core%20Specification.md).

### ZIP without a library

Use [PKWARE ZIP §§4.3–4.4](https://pkware.cachefly.net/webdocs/casestudies/APPNOTE.TXT), single disk, little-endian, method 0 (stored), version needed 10, ASCII entry names, flags zero, fixed DOS date 0x0021 and time zero. No extra fields, descriptors, directory entries or comments. Compute payload sizes and ZIP CRC-32 on the encoded bytes first. The [CRC-32/ISO-HDLC check](https://reveng.sourceforge.io/crc-catalogue/17plus.htm#crc.cat.crc-32-iso-hdlc) on ASCII `123456789` is 0xCBF43926.

| Record | Signature as unsigned integer | Layout check |
|---|---|---|
| Three local entries | `0x04034b50` | 30 fixed bytes, name, payload. Stored and original sizes equal. |
| Three central records | `0x02014b50` | 46 fixed bytes, name. Match local CRC, sizes and name. Offset points to the local signature from byte zero. |
| End of central directory | `0x06054b50` | 22 bytes. Both entry counts equal 3. Give central byte length and start offset. |

With these exact names the central directory occupies 184 bytes. Total plate size equals the three XML byte lengths plus **342 bytes**. Reject sizes or offsets needing ZIP64 before allocating. Set a smaller practical memory limit for the desktop.

## Binary STL

Write an 80-byte zero-padded ASCII header avoiding a leading `solid`, then the unsigned 32-bit triangle count. Each 50-byte record has a unit outward normal and three ordered XYZ vertices, all float32, then an unsigned 16-bit zero. Use explicit little-endian [DataView writes](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/DataView/setFloat32) throughout. Compute normals from the exported vertex order. Verify exactly **84 + 50 × triangle count** bytes. STL has no reliable units or part identities. Label the download in millimeters. See the [Library of Congress binary layout](https://wwws.loc.gov/preservation/digital/formats/fdd/fdd000505.shtml).

## Release checks

1. Reparse the actual bytes in memory. Check indices, finite coordinates, nonzero triangle areas, opposite use of each edge exactly twice, one closed fan per vertex, outward orientation, expected connected components and no self-intersections. Retest after float32 conversion. Through-holes are intentional. Check clearances and plate bounds independently of manifoldness.
2. Compare reconstructed bounds, volumes and triangle counts across formats per part. A 10 mm cube with 12 triangles should occupy 684 STL bytes and enclose 1,000 mm³. Test two separated copies, an asymmetric part and a name containing `&` and non-ASCII text.
3. Reject a damaged payload, wrong CRC, dangling build reference, missing triangle, reversed face and collapsed narrow gap. Round-trip the recipe and compare repeated output bytes. Open a representative plate in the intended slicer and inspect part count, dimensions, first layers and surviving gaps. Record separately whether a physical print was tested.
4. Keep the HTML self-contained. On a user download action encode text with [TextEncoder](https://developer.mozilla.org/en-US/docs/Web/API/TextEncoder/encode), use byte-backed Blobs and release [object URLs](https://developer.mozilla.org/en-US/docs/Web/URI/Reference/Schemes/blob) after use. Use [model/3mf](https://www.iana.org/assignments/media-types/model/3mf), [model/stl](https://www.iana.org/assignments/media-types/model/stl) or `application/json`. Generate only the requested file. No temporary archives, background saves or printer commands are necessary.
