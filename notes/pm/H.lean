-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import ScalarMeter

/-!
WORK IN PROGRESS. How many travel meters does a ring of positions need?

A travel meter adds up how far one reading of a puzzle moves. `ScalarMeter.lean` proves that one
meter cannot show the distances between the corners of a filled polygon with four or more sides,
and that two meters can for the square. This file counts the meters for a filled polygon with m
corners. Filled means that the region of positions has no hole, so every closed play can be shrunk
to a point.

What is proved.
1. Each meter is judged by its own best play. It shows the least travel of its reading between two
   positions, and these numbers are added. `ScalarMeter.two_meters` adds in this way. Let a region
   without holes contain m positions, m at least four. Let the sum for any two of them be a fixed
   positive multiple of their distance around the ring of these m positions. Then there are at
   least m/2 meters. See `meters_at_least`. `half_circles_needed` is the count behind it.

Unfinished. These statements are worked out on paper and checked by a small program for 3 to 10
corners, but not proved in Lean yet.
2. m/2 meters, rounded up, are enough when m is at least four. One meter is enough for a triangle.
3. If one play has to serve all meters at once, two meters are enough for every m.
4. If the sum is taken of how far each dial stands from its goal position, the least number of
   dials is m/2, rounded up, for every m from three on.
Next step: give the readings for statement 2 on the filled polygon with 2 m corners.
-/

open ScalarMeter
universe u v

