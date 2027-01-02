module

public import Solution

@[expose] public section

/-!
# Check the public statements and their transitive axioms

Run this file after building the library. Each guarded command is expected
to print exactly the three standard Lean axioms below.
-/

#check Erdos89.erdos_89
#check Erdos89.erdos_89_finset
#check Erdos89.erdos_89_theta

/-- info: 'Erdos89.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.degree_bound

/-- info: 'Erdos89.first_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.first_box

/-- info: 'Erdos89.box_improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.box_improvement

/-- info: 'Erdos89.terminal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.terminal_bound

/-- info: 'Erdos89.planar_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.planar_bound

/-- info: 'Erdos89.erdos_89_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.erdos_89_finset

/-- info: 'Erdos89.erdos_89' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.erdos_89

/-- info: 'Erdos89.erdos_89_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.erdos_89_lower

/-- info: 'Erdos89.grid_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.grid_upper_bound

/-- info: 'Erdos89.erdos_89_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.erdos_89_theta

-- Show the final results even when the silent guards all succeed.
#print axioms Erdos89.erdos_89
#print axioms Erdos89.erdos_89_theta

/-- info: 'Erdos89.planar_distinct_distances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.planar_distinct_distances

/-- info: 'Erdos89.minimal_distinct_distances_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos89.minimal_distinct_distances_theta
