# Filing for departure_movers

Files: research/universal/departure_movers.md (written, no second reading), research/universal/departure_quadratic.md (draft). No Lean and no programs.

## research/open_questions.md, section "Exact departure and affordable paths"

Use this row in place of the row "Departure beyond dimension four" (it also replaces the row proposed in the filing of departure_dimension.md):

| [Departure beyond dimension four](universal/departure_movers.md) | A [test on links](universal/departure_criterion.md) decides departure in every dimension (`departure_all_dimensions`). A source of dimension D needs only ⌈(D+2)/6⌉ loose movers (`departure_movers`), and ⌈(7·2^(d-2)-1)/6⌉ suffice for every complex of dimension d that has a device. The cone on a product of two 2-spheres needs exactly [six pose dimensions](universal/departure_dimension.md) and one loose body. Written proofs without a second reading. At least ⌈(d+1)/6⌉ movers are sometimes needed. | (D) Finish the [draft](universal/departure_quadratic.md) that lowers the bound to order d²/4, starting with its list of open steps. Then decide whether linear growth is possible. With the final pose prescribed too, decide between one and two bodies for the same cone. |

## INDEX.md, row D of the table of steps

Replace "A bound on the number of movers" by "A second reading of the bound on movers (`departure_movers`), and any bound on size, prices or tolerance".

## index/theorems.md, section "Departure"

Add after `departure_all_dimensions` (after `departure_size` if that entry is present):

### departure_movers
- status: written
- where: research/universal/departure_movers.md
- says: A source of dimension D with departure can be replaced by the whole captive region of ⌈(D+2)/6⌉ loose bodies, or by D+2 sliders. For every complex of dimension d at least two that has a device, ⌈(7*2^(d-2)-1)/6⌉ loose bodies suffice, with both ends and with one positive clearance for all requests. The cone on S^2 x S^2 needs exactly one loose body or six sliders. In dimension d at least five some complex needs ⌈(d+1)/6⌉ bodies.
- limits: Written proof without a second reading. The reading is a function of the full pose that no part displays. Size of the parts, hidden travel and the amount of clearance are not bounded.
- for: D
- needs: departure_all_dimensions departure_size departure_six one_body

## research/families.csv

departure_movers,From pose dimensions to solid parts,universal/departure_movers.md,Statements,motion,loose bodies or sliders with a reading of the full pose,follow every continuous timed path,semialgebraic reading of full pose,leave every hidden pose on time,loose movers,proof,a source of dimension D needs at most the ceiling of (D+2)/6 loose bodies and the cone on a product of two 2-spheres needs exactly one,written without a second reading and no bound on part size or prices or tolerance,departure_criterion departure_dimension one_body collar_lift

## index/lean.csv, index/known.md, index/dead_ends.md

Nothing to add. The draft departure_quadratic.md gets no theorem entry.

## Small corrections in linked notes

research/universal/departure_criterion.md, Corollary 5: "no uniform bound is proved" can be followed by "A bound from d alone is in [departure_movers.md](departure_movers.md)." research/departure/bridge_atlas.md: the count of 14 movers can be followed by "Two suffice by Theorem 2 of [departure_movers.md](../universal/departure_movers.md), which has no second reading."
