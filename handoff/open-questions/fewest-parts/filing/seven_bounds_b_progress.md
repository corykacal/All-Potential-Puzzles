# Progress: row "Do 25 triangles force 33 edges at order seven?" (research/spaces/seven_bounds.md)

The question concerns SUPPORTS (rationally independent triangle columns, minimally dependent mod 7). For arbitrary
complexes (9,34,25) is trivial: add one unused edge to the (9,33,25) example.

## Hand proof that no support has counts (9,34,25) (status: written, program check still running)
Notation of the note: s = 3f-2e, g = e-v+1-f. Put u = v+g = e+1-f. Then e = 3u-3+s, f = 2u-2+s.
Claim: s = 7 forces u >= 11, so e >= 37 and f >= 27. The open case (9,34,25) has s=7, u=10. Excluded.
1. s=7: H is four paths hub A to hub B of lengths 1,2,2,2, all degree 3, rows P=(2,-1,0), Q=(0,2,-1), R=(-1,0,2), S=(-1,-1,-1) (note).
2. Cut along H: exactly three oriented pieces, one per color (note; uses only independence, so any g).
   Sum of Euler characteristics = n-(v-5)+3-g, n = number of interior vertices of the cut surfaces.
3. Piece j has chi_j = 1-t'_j with t'_j >= 0, i_j interior vertices. Put t_j = i_j+t'_j. Then sum t_j = v-5+g = u-5.
4. Piece with rim length b on w labels has b-3+3t ordinary edges, all distinct pairs outside H inside at most w+i labels:
   b-3+3t <= C(w+i,2)-M <= C(w+t,2)-M, M = number of H edges on the w rim labels.
5. Direct path = S: each (w,b,M)=(4,7,5): t>=2 each, sum>=6.
   Direct path = P (others by rotation): (4,6,5) t>=2; (4,7,5) t>=2, equality uses every pair; (5,8,7) t>=1, equality uses every pair.
   Sum 5 would make the last two both use the pair Wq-Ws. So sum >= 6, u >= 11. QED

## Next
exhaustive program check; table of all (s,u) with nine and ten vertices; is u=11 reached at s=7 ((10,37,27) or (11,37,27))?
## Computed (own program, patches grown triangle by triangle, any genus, connectedness built in)
s=7: least ordinary edges per patch (10,10,10) or (9,10,8), matches hand. v=9: none with 27 (so (9,34,25) excluded).
v=10: none with (10,37,27), none with (10,40,29). v=11: (11,37,27) exists (8+64 labeled-up-to-order solutions).
Running: (10,43,31). Then s=8 at nine vertices (35,26), and s=9..12.
