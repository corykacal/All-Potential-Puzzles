State: UNFINISHED first save. Plan and claims only; proofs and counts follow in later saves.

# Few bodies: what the face bound needs, upper bounds, and the trade-off

Planned results:
1. Hypotheses of the component bound of few_bodies.md, each with an example that escapes when it is dropped
   (one-directional service, readings that merge components, transcendental curved walls, degrees of freedom instead of bodies).
2. One body serves every rule on n switches with 5V + 30E + 25 tetrahedra (V legal settings, E legal moves): a corridor machine.
3. Rules with isolated legal settings (parity): m bodies with about 6m 2^{(n-1)/(6m)} contact fields, from the hardware theorem of one_body.md,
   against the lower bound 2^{(n-1)/(12m) - 8.5} tetrahedra. So Theta(n / log n) bodies is the threshold for polynomial size for parity.
4. Marker readings with one fixed plane per switch: a body shows every pattern of at most 13 of its switches, so m >= n/13 for rules
   in which every 14 switches take all values.
5. Every circuit rule is a network of rules between pairs of parts for every grouping of 37n + 40g + 19 pieces (Lean, FewBodiesUpper.lean).
