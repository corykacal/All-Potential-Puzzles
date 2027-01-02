# State of every file in this folder

Saved 2027-01-02, 01:35 UTC. "Checked" means that one other agent went through the written proof. It does not mean Lean.
Nothing in this folder has a Lean proof. The Lean proofs of related statements are in `proofs/`.

| File | What it claims | State |
|---|---|---|
| unreviewed/C1.md | No fixed number of travel meters reaches every finite homotopy type | Checked, holds after one constant is changed. See reviews/C1_travel_meters.md |
| reviews/C1_travel_meters.md, addendum | A sharper bound, n at most D + m - 1 | Unconfirmed. Nobody has checked it |
| unreviewed/D1.md, sections 3 to 5 | Exact test for immediate departure, every dimension | Checked, holds after two small repairs, if section 2 holds. See reviews/D1_departure_part2.md |
| unreviewed/D1.md, sections 1 and 2 | The cone device (Proposition B) that the test depends on | Unconfirmed. The check was cut off. One repair is already known: restrict the charts to a larger cube |
| unreviewed/A2.md and A1.md Theorem 3 | One travel dial cannot show solution length over a filled square. Two can | Checked, holds after three small repairs. Finite form proved in proofs/ScalarMeter.lean |
| unreviewed/B3.md | A machine with hidden parts that keeps the cost a player can guarantee | Checked, holds after repairs. One drawn part is wrong and one side claim is false for some prices. See reviews/B3_hidden_parts.md |
| unreviewed/E1.md | Exact distance budgets with loose parts, read through slits | Checked, no gap found |
| unreviewed/E2.md | Raw travel at nominal prices fails | Checked, holds after one repair |
| unreviewed/A1.md Theorems 1 and 2 | Four loose parts give rules, solution space and length together | Unconfirmed. The check was cut off. Now with the PC thread |
| unreviewed/B1.md, B2.md | One plan that works from every hidden pose | Unconfirmed. The check was cut off |
| unreviewed/C2.md | Limits for travel meters near the shortest trip | Unconfirmed. Its guess that a fixed number of meters is enough is wrong, by C1 |
| unreviewed/D2.md | Departure in every dimension, partial | Unconfirmed on its own. Part 2 of the D1 check agrees with its conditions |
| unreviewed/F.md | Inventory of what the older claims rest on | Working note |
| prior_work/*.md | Search for earlier publications | Partial. Sources were read through a tool that returns digests, so check wording against the papers before quoting |
| checks/ | Scripts for the notes and for the finished checks | They test small cases and formulas. They prove nothing in general |
| drafts/ | Scripts from the checks that were cut off: R3 (D1 section 2), R5 (A1), R9 (B1, B2), R10 (compact machine) | Unfinished. Not all of them may run |
