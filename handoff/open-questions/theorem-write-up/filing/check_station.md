# Order of files for lab/check_station.py

Each of these files says "Prepend" in its header and has no `import` line. The checker reads only `import` lines and its table `DEPS`. Without an entry it reports "unknown namespace", although the proof is fine. Entries for `DEPS`:

```python
    'BlindLatch': ('PlatesOnRods', 'OneLatch'),
    'BlindPlay': ('UniversalPuzzle',),
    'BuildingBlocks': ('PlatesOnRods', 'OneLatch'),
    'CircuitBox': ('UniversalPuzzle',),
    'EndlessRails': ('PlatesOnRods', 'OneLatch'),
    'FreeLabels': ('UniversalPuzzle', 'SwitchCount'),
    'GoalDoor': ('PlatesOnRods', 'OneLatch'),
    'LongSolutions': ('PlatesOnRods',),
    'NoIdleLoops': ('UniversalPuzzle',),
    'OneLatch': ('PlatesOnRods',),
    'OneTimeParts': ('PlatesOnRods', 'OneLatch'),
    'PuzzleLimits': ('UniversalPuzzle',),
    'RodKinds': ('UniversalPuzzle', 'PuzzleLimits', 'PlatesOnRods'),
    'RodKindsAll': ('UniversalPuzzle', 'PuzzleLimits'),
    'SlimBox': ('UniversalPuzzle', 'CircuitBox'),
    'SmallLatch': ('UniversalPuzzle', 'CircuitBox', 'SlimBox', 'PlatesOnRods', 'OneLatch'),
    'SmallLoops': ('UniversalPuzzle', 'NoIdleLoops', 'LoopsKept'),
    'SmallestRatchet': ('PlatesOnRods', 'OneLatch'),
    'SolidLoops': ('UniversalPuzzle', 'NoIdleLoops', 'LoopsKept', 'PlatesOnRods'),
    'SwitchCount': ('UniversalPuzzle',),
```

LatchBox imports OneLatch, which then needs PlatesOnRods in front of it. Check that the program follows `DEPS` of imported files too.

With these entries the checker accepts every file named here, and also EndlessParts, LatchBox, JoinedBoxes and UniversalTarget. It was run on a copy of the library.
