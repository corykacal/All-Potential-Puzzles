# A block of identical balls that runs a marble machine

Status of this file: early draft. Nothing in it is checked by a program or by Lean. The numbers below are hand calculations. An unfinished program stops with an error in its layout step.

## The idea

A ball looks the same after every turn. If all moving parts are identical balls in closed tunnels of a solid block, a pose of the parts in space is nothing more than the list of ball centres. Two balls do not overlap exactly when their centres are at least one diameter apart.

## Draft of the construction (ball radius 14, diameter 28)

- Every ball has its own tunnel. The tunnel is the set of points within distance 14 + d of a straight segment (its track). The number d is the clearance.
- A contact joins two perpendicular tracks at a contact point O. The first track ends in O (foot end). The second track runs along a direction g perpendicular to the first. It is shifted sideways by 12, perpendicular to both, and it starts 8 after O (pulled end).
- If the first centre is at distance X from O along its track and the second centre at distance Z from O along g, the squared distance of the centres is X^2 + Z^2 + 144. The balls are apart when this is at least 784.
- Tracks are laid out so that the two contact points of a ball are 34 apart. A ball belongs to the station whose contact point is nearer, so within 17.
- Both balls in the near half: X^2 + Z^2 + 144 is at most 289 + 289 + 144 = 722, less than 784. So the near halves exclude each other, with room to spare. There is no place half way where a ball could hide from both of its neighbours.
- One ball at its far end: at least 26^2 + 144 = 820, more than 784. So a ball at its far station never disturbs the other.
- A foot end can carry two contacts, at shifts (8, 12) and (-8, -12). The two second balls are then at distance at least sqrt(832), more than 28. This is a branch.

## Why relays are needed

The balls that touch one station lie within a bounded distance of it. So a large conflict graph that spreads fast (an expander) cannot be made of direct contacts only. Long conflicts are carried by chains of relay balls. In a chain each ball has two stations and each contact says "ball i forward excludes ball i+1 back". Contacts that meet head-on lose a little at every link, because a relay ball can wait in the middle. The contact above does not.

## Why a Y track is not enough

If every track is a tree and every conflict forbids "first ball beyond a cut, second ball beyond a cut", the allowed set is closed under the median of three arrangements. "At least one of three" is not closed under medians. So three-way choice needs a track with a loop. Plan: a square loop with four stations, two of them standing for the same station.

## Homotopy type (plan)

Let every ball roll to its nearest station, all at the same speed. In each touching pair the near ball has X at most 17 and the other ball has Z at least sqrt(784 - 144 - 289), about 18.7. So the distance grows while they roll. This shrinks every cell of nearest-station arrangements to a point and gives the cube complex of the abstract machine.
