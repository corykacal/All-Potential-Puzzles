import sys
H=sys.argv[1]
def sub(path, pairs):
    s=open(path).read()
    for a,b in pairs:
        assert s.count(a)==1,(path,a[:60],s.count(a))
        s=s.replace(a,b)
    open(path,'w').write(s)
sub(H+'/research/departure/graph_sweeps.md',[
 ("is a family with infinitely many shrinking circles really needed? It is needed. There is",
  "is a family with infinitely many shrinking circles really needed? Finite graphs do not suffice, so among one-dimensional parameter spaces something like the shrinking circles is needed. There is"),
 ("Status: the device and its lifting theorem are written (complete proof, no second reading). The torus test and the list of links allowed by finite graphs are written, and rest on the exit bounds of the linked notes. The failure for shrinking circles is the theorem of [the compact probe](compact_probe.md), reread here without finding a gap.",
  "Status: the device and its lifting theorem, the torus test and the list of links allowed by finite graphs are reviewed (complete proof that passed a complete [second reading](graph_sweeps_review.md)). The last two rest on the exit bounds of the linked notes. The failure for shrinking circles is the theorem of [the compact probe](compact_probe.md), reread twice without finding a gap. The second reading also proves that a single disk of parameters can replace the torus. That addition is written, with no second reading of its own."),
])
sub(H+'/filing/graph_sweeps.md',[
 ("Status of the results: written, complete proof, no second reading. No Lean file.",
  "Status of the results: reviewed, complete proof that passed a complete second reading in `research/departure/graph_sweeps_review.md`. The disk theorem in that review is written, with no second reading of its own. No Lean file."),
 ("Files: `research/departure/graph_sweeps.md`, `lab/test_graph_sweeps.py`.",
  "Files: `research/departure/graph_sweeps.md`, `research/departure/graph_sweeps_review.md`, `lab/test_graph_sweeps.py`, `lab/test_graph_sweeps_turn.py`. Extra rows for the disk theorem are in `filing/graph_sweeps_review.md`."),
 ("written without a second reading and three or more walls are open","passed a second reading and three or more walls are open"),
 ("Finite graphs do not suffice as parameters, by [a device over the cone on a shell](graph_sweeps.md). A single torus does.",
  "Finite graphs do not suffice as parameters, by [a device over the cone on a shell](graph_sweeps.md). A single torus does, and so does [a single disk](graph_sweeps_review.md#one-disk-is-enough)."),
 ("- instead: compact_probe, or requests indexed by one torus","- instead: compact_probe, or requests indexed by one disk or one torus"),
 ("No entry proposed before a second reading.",
"""Under "## Departure":

### graph_sweeps
- status: reviewed
- where: research/departure/graph_sweeps.md; research/departure/graph_sweeps_review.md
- says: One device over the cone on a spherical shell follows every family of timed plays indexed by a finite graph, also with both hidden ends prescribed. No device over that cone follows the interval with shrinking circles. In dimension four a device for all families on one circle forces every vertex link to be a three-sphere with open balls removed, and a device for all families on one torus exists exactly when the section link test holds.
- limits: Nothing is in Lean. The source has dimension nine, or eight with free final poses, and no minimum is known. Whether the cone over three or more walls has such a device is open.
- for: D limit
- needs: exit_links compact_probe section_extension"""),
])
