# A table of all cited papers

**Partial work.** `index/citations.csv` has one row for each of the 715 papers that the repository cites by arXiv number, DOI or publisher number: title, first author, year and how the row was checked. `lab/citations.py --check` fails if a note cites a paper without a row, so a wrong number is noticed.

| How checked | Rows |
|---|---|
| first page read | 495 |
| title found; id not seen with it | 60 |
| title in a reference list | 39 |
| no | 35 |
| title and id in search results | 32 |
| publisher page | 26 |
| Crossref record | 15 |
| OpenAlex record | 10 |
| title in the publisher address | 3 |

"no" means that title and author were not yet compared. A title match says that the number belongs to the named paper. It does not say that the paper proves what the note claims.

Six wrong citations in `index/known.md` and one in `research/universal/departure_limits.md` were corrected. They are in `../merged.patch`.

## Left to do

Open these 35 papers, fill in the row and compare with the note:

- arXiv:0802.3414
- arXiv:1009.0452
- arXiv:1710.05140
- arXiv:1905.00134
- arXiv:2210.09408
- arXiv:2307.14143
- arXiv:2405.15724
- arXiv:2412.20079
- arXiv:2504.16762
- arXiv:2603.02796
- arXiv:2612.23692
- arXiv:2612.35195
- arXiv:2612.45855
- arXiv:2612.46944
- arXiv:cs/9910024
- arXiv:math/0612050
- doi:10.1007/bf01189068
- doi:10.1007/bf01736688
- doi:10.1016/0020-0190(95)00083-o
- doi:10.1137/0219033
- doi:10.2478/rmm-2025-0007
- doi:10.4230/lipics.concur.2026.37
- doi:10.4230/lipics.stacs.2013.574
- pii:S0004370206000075
- pii:S0022000096900033
- pii:S0022039602000219
- pii:S0094114X12002212
- pii:S0095895685710118
- pii:S009784932030056X
- pii:S0195669818300325
- pii:S0377221707012106
- pii:S0890540185711340
- pii:S0925772115000280
- pii:S092664100400103X
- pii:S1570866717300370

Web addresses without a number are not in the table. `../raw/citation_notes/ids_oth.txt` lists them with the notes that use them. Nobody compared them yet.
