import re
def sub(f,pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a[:70]); s=s.replace(a,b)
    open(f,'w').write(s)
sub('dims.js',[
 ("  bore: 6.8,","  skirtT: 7, skirtR: 22, // one round plate under each disc does the work of the fins: upside down, the gem rises at most skirtT short of the storey and stays in its hole\n  bore: 6.8,"),
 ("padW: 17.4, padH: 13,","padW: 22, padH: 18,"),
 ("roofFlat: 32.5,","roofFlat: 30,"),
 ("handleEye: 6, handleBar: 4.3,","handleEye: 19, handleBar: 5, handleRise: 9,"),
])
sub('solids.js',[
 ("basket = ex(cheeks, D.cheekEnd, low + 0.01).subtract(funnel), fins = many(D.fins.map(a => ex(rect(a === 180 ? 11 : a % 90 ? 13.1 : 9, D.finR, -D.finT / 2, D.finT / 2), D.finEnd, low + 0.01).rotate([0, 0, a])));",
  "basket = ex(cheeks, D.cheekEnd, low + 0.01).subtract(funnel), sk = low - D.skirtT, skirt = lathe([[0, sk], [D.skirtR - 1.2, sk], [D.skirtR, sk + 1.2], [D.skirtR, low + 0.01], [0, low + 0.01]]).subtract(ex(hole.add(rect(p, 60, -m, m)), sk - 1, low + 0.02)).subtract(funnel);"),
 ("many([disc.subtract(ex(slit(1).add(slit(-1)), low - 1, top + 1))","many([disc.add(skirt).subtract(ex(slit(1).add(slit(-1)), sk - 1, top + 1))"),
 ("hub, basket, fins])","hub, basket])"),
 ("cyl(0.9, low - 1, low + 0.7).translate([21, 0, 0])","cyl(0.9, sk - 1, sk + 0.7).translate([19.4, 0, 0])"),
 ("for (let k = 0; k < 4; k++) s = s.subtract(ex(poly([[-0.9, -0.02], [0.9, -0.02], [0, 0.88]]), -7, 7).rotate([90, 0, 90]).translate([0, D.padTop - D.padH / 2 + 2.6 * (k - 1.5), 0])); // thumb ribs",
  "for (const q of [1, -1]) { const v = (w, d) => thin(poly([[-7.5, 0], [0, 6], [7.5, 0], [7.5, -w], [0, 6 - w], [-7.5, -w]].map(([x, y]) => [x, q * (y + w / 2 + 1.2)])), d), cut = (a, b) => M.hull([a, b]); // two bold arrowheads: this part goes up and down\n    for (const h of [1, -1]) { const half = ex(rect(h > 0 ? 0 : -60, h > 0 ? 60 : 0, -60, 60), -9, 9); s = s.subtract(cut(v(2.6, -0.02).intersect(half), v(0.4, 1.1).intersect(half)).translate([0, D.padTop - D.padH / 2, 0])); } }"),
 ("translate([2.6 * (k - j / 2), D.headTop - 0.7, depth - 2.2])); // dimples on the head","translate([2.6 * (k - j / 2), D.footLow - 0.3, depth - 2.2])); // dimples under the foot"),
 ("loop = X.hull([circle(r, 0, zc), rect(-r, r, 0, 3)]).intersect(rect(-r, r, 0, 60)).subtract(circle(e, 0, zc));",
  "zr = D.handleRise, arch = (q, lo) => X.hull([circle(q, 0, zr), rect(-q, q, lo, zr)]).intersect(rect(-q, q, lo, 60)), loop = soft(arch(r, 0).subtract(arch(e, 3.4)), 0.01, 2.5);"),
 ("zc = e + 2.6, ",""),
 ("const { M, X, circle, rect, poly, ex, dense, bevel } = K, hex","const { M, X, circle, rect, poly, ex, dense, bevel, soft } = K, hex"),
])
sub('housing.js',[
 ("arch = soft(poly([[-f, bot], [f, bot], [f, t - f + 5], [5, t], [-5, t], [-f, t - f + 5]]), 1, 0)","arch = rect(-f, f, bot, t - f).add(circle(f, 0, t - f))"),
 ("const cup = cyl(C, bot, sill - 0.6).add(cyl(C, sill - 0.6, sill, C - 0.6)).translate([G, 0, 0])",
  "const porch = o => K.X.hull([circle(C - o, G, 0), rect(D.doorFace, D.doorOut, -f + o, f - o)]), cup = ex(porch(0), bot, sill - 0.8).add(blend(thin(porch(0), sill - 0.81), thin(porch(0.8), sill)))"),
 ("const { M, rect, circle, poly, ex, cyl, lathe, many, soft } = K, bot","const { M, rect, circle, poly, ex, lathe, many, blend, thin } = K, bot"),
 ("s = s.subtract(cyl(0.9, -0.7, 1).translate([29.6, 2.6 * (k - j / 2), 0])","s = s.subtract(cyl(0.9, bot - 1, bot + 0.7).translate([26, 2.6 * (k - j / 2), 0])"),
 ("[-w, v0], [0, v0 - w], [w, v0]","[-w, v0], [-3.5, v0 - w + 3.5], [3.5, v0 - w + 3.5], [w, v0]"),
])
sub('motion.js',[]) 
