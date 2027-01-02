# Filing text for unequal gains and the gears (2,3,4)

## research/open_questions.md, section "Exact departure and affordable paths"

Replace the row "Optimal repeatable travel with unequal gains" by:

| [Optimal repeatable travel with unequal gains](travel/torn_programs.md) | An integer inequality gives the exact factor for infinitely many triples with different gains. For (2,3,4) it fails by 174 against 169. There the factor lies strictly between 5.8992 and 5.9164, and every mixture of integer right inverses costs at least 5.9171, so tearing the hidden motion along cells strictly helps. | (cost D) Prove 5.9019 for (2,3,4) with main loops at two levels. Decide for which triples torn programs beat integer rules. They do not for (1,1,m) with odd m at least 3. |

## research/travel/drive_opt.md, end of "When does preview help for general integer gears?"

The exact price for many further triples, and bounds for $(2,3,4)$, are in [torn programs](torn_programs.md).

## research/families.csv

torn_programs,Hidden motion torn along cells of settings,travel/torn_programs.md,Torn programs,motion,integer gears with one invisible direction,turn wheels to follow a route known in advance,route and all returns,minimize worst total travel,Euclidean travel,proof,one integer inequality gives the exact factor for infinitely many unequal gear triples and for (2 3 4) torn programs beat every mixture of integer rules with the factor between 5.8992 and 5.9164,exact factor for (2 3 4) open and finite certificates by program only,drive_opt advance_control frame_price

In the row drive_opt the limit field can end with "more exact prices in torn_programs".

## index/known.md

No entry.

## index/dead_ends.md

### integer_rules_only
- tried: Find the exact advance price of unequal gears as the best mixture of integer right inverses, matched by crossing families in the dual directions.
- why: For the gears (2,3,4) a program torn along the edges of a cell costs at most 5.9164 in mean while every mixture of integer rules costs at least 5.9171.
- where: research/travel/torn_programs.md
- instead: Use the one-loop integer test first. When it fails, allow hidden partial turns along cell edges on the player's side.
- for: cost

## index/lean.csv

No entry.
