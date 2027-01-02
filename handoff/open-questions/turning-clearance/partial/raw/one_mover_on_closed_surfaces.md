# One mover on closed surfaces: recovered commands

**Nothing was computed on this question and no result was printed.** The only program used was the repository's own search. The run log of both attempts holds only the reading of existing notes, listed here. There were no web searches.

## First attempt, orientable surfaces

**List repo notes and locate the row**

```bash
cd /tmp/w/repo && ls && wc -c INDEX.md research/open_questions.md research/departure/*.md | tail -50; grep -n -i "closed surface\|one mover" research/open_questions.md | head; which leanq; ls /mnt/project-files/handoff/open-questions/turning-clearance/ 2>/dev/null
```

**Read surface_prior note**

```bash
cd /tmp/w/repo && cat research/departure/surface_prior.md
```

**Read surface_mesh note**

```bash
cd /tmp/w/repo && cat research/departure/surface_mesh.md
```

**Read the finite lever construction**

```bash
cd /tmp/w/repo/research/departure && sed -n '/limiting pose diagram/I,$p' surface_body.md | head -330
```

**Check for prior notes, related files and index style**

```bash
ls -la /tmp/w/*/ | grep -i surf; ls /tmp/w | grep -i second; cd /tmp/w/repo; for q in "closed orientable surface position space one mover number of convex pieces upper bound exponent" "fold mirror unfolding reflection of a region in three translations with slits" "genus of region between unions of convex sets"; do python3 -B lab/find.py --new "$q" | cut -c1-400 | head -12; echo ----; done; sed -n 1,40p lab/test_surface_mesh.py; grep -n "surface_mesh" -r index research/open_questions.md INDEX.md lean.csv 2>/dev/null | cut -c1-500 | head; cat /mnt/project-files/handoff/open-questions/turning-clearance/index_rows/hidden-loose.md | head -40
```

## Second attempt, surfaces without orientation

**Read the open-question rows and the surface mesh note**

```bash
cd /tmp/w/repo; grep -n -i "closed surfaces" research/open_questions.md; wc research/departure/surface_*.md research/universal/manifold_bars.md; cat research/departure/surface_mesh.md; ls -la /tmp/w/one-mover-surfaces; ls /mnt/project-files/handoff/open-questions/turning-clearance/ /mnt/project-files/handoff/open-questions/turning-clearance/research/departure
```

**Read the prior-work note on surfaces**

```bash
cd /tmp/w/repo; cat research/departure/surface_prior.md
```

**Read the surface body note**

```bash
cd /tmp/w/repo; cat research/departure/surface_body.md
```

**Read the twisted-surface and minimum-surface notes**

```bash
cd /tmp/w/repo; cat research/departure/surface_twist.md; sed -n 1,104p research/departure/surface_min.md
```
