# Progress on ten_trades (twelve labels, four trades)

**Settled: yes.** Four independent Pasch trades on twelve labels give all twelve nonorientable ranks, exactly r = 1 + x + 2y + 3z + 5w.
Certificate and plain python checker: lab/test_twelve_trades.py (all 16 corners: pair counts, links, connected, nonorientable,
integral homology of board and of resolved surface by Smith reduction, cup rank by binary elimination). It also reproduces the nine and ten label tables.

Board (a = ten, b = eleven). Core: 017 01b 023 02a 046 04a 058 069 08b 124 136 13a 189 19a 239 247 26a 28b 348 349 35b 368 37b 457 46b 48a 567 5ab
X0 037 059 35a 79a  X1 035 079 37a 59a
Y0 156 178 258 267  Y1 158 167 256 278
Z0 12b 145 259 49b  Z1 125 14b 29b 459
W0 68a 69b 789 7ab  W1 689 6ab 78a 79b

Lower bound (easy): one trade changes the extra copies by at most 6, since it changes 6 links and each by at most one cycle.
So t trades giving all k=(n-3)(n-4)/6 ranks need t >= ceil(log2 k) and t >= ceil((k-1)/6). Four is least for n=12.
Single jump of six exists at n=12 (rank 9 to 3), which is impossible at n=10.
Search program: lab/trade_search.cpp. Open follow-up being tried: n=13 (15 ranks, 4 trades, best found 14), n=15 (22 ranks, 5 trades, best 20).
