import P13.MixGrammar

/-! MIX has an MCFG of fan-out two and rank two (Salvati), and is not context-free. -/

#check @P13.Mix.two_values
#check @P13.Mix.winds_once
#check @P13.Mix.decompose
#check @P13.Mix.inv_iff
#check @P13.Mix.lang_eq
#check @P13.Mix.mix_target

-- the grammar and the language are the printed notions
example : P13.General.lang P13.Mix.G =
    {w : List (Fin 3) | w.count 0 = w.count 1 ∧ w.count 1 = w.count 2} := P13.Mix.lang_eq
example : (∀ X, P13.Mix.G.fan X ≤ 2) ∧ ∀ X r, (X, r) ∈ P13.Mix.G.rules → r.rank ≤ 2 :=
  ⟨P13.Mix.fan_le, fun _ _ => P13.Mix.rank_le⟩

#print axioms P13.Mix.gauge_ite
#print axioms P13.Mix.edge_a
#print axioms P13.Mix.edge_b
#print axioms P13.Mix.edge_c
#print axioms P13.Mix.pass_append
#print axioms P13.Mix.pass_nonneg
#print axioms P13.Mix.pass_zero
#print axioms P13.Mix.pass_pos
#print axioms P13.Mix.up_per
#print axioms P13.Mix.dn_per
#print axioms P13.Mix.edge
#print axioms P13.Mix.lft_per
#print axioms P13.Mix.pass_out
#print axioms P13.Mix.pass_in
#print axioms P13.Mix.around
#print axioms P13.Mix.lft_const
#print axioms P13.Mix.two_values
#print axioms P13.Mix.mem_cyc
#print axioms P13.Mix.ray_gauge
#print axioms P13.Mix.rays_gauge
#print axioms P13.Mix.ray_sum
#print axioms P13.Mix.up_sum
#print axioms P13.Mix.dn_sum
#print axioms P13.Mix.up_append
#print axioms P13.Mix.dn_append
#print axioms P13.Mix.ray_left
#print axioms P13.Mix.rays_left
#print axioms P13.Mix.rays_right
#print axioms P13.Mix.up_left
#print axioms P13.Mix.div_step
#print axioms P13.Mix.up_right
#print axioms P13.Mix.ends
#print axioms P13.Mix.sign_unit
#print axioms P13.Mix.simple_winding
#print axioms P13.Mix.glue
#print axioms P13.Mix.longest_back
#print axioms P13.Mix.back_removed
#print axioms P13.Mix.ne_nil_of_disp
#print axioms P13.Mix.winds_once
#print axioms P13.Mix.simple_of_irreducible
#print axioms P13.Mix.corner
#print axioms P13.Mix.sum_ge_two
#print axioms P13.Mix.tight_stuck_false
#print axioms P13.Mix.Erase.disp
#print axioms P13.Mix.Erase.nil
#print axioms P13.Mix.Erase.split
#print axioms P13.Mix.Erase.head
#print axioms P13.Mix.Erase.last
#print axioms P13.Mix.erase_tight
#print axioms P13.Mix.Avoid.of_ends
#print axioms P13.Mix.Stuck.erase
#print axioms P13.Mix.stuck_false₂
#print axioms P13.Mix.disp_map
#print axioms P13.Mix.good_renaming
#print axioms P13.Mix.Avoid.map
#print axioms P13.Mix.stuck_false
#print axioms P13.Mix.two_ends
#print axioms P13.Mix.decompose
#print axioms P13.Mix.one_child
#print axioms P13.Mix.letters_sum
#print axioms P13.Mix.sound
#print axioms P13.Mix.apply_one
#print axioms P13.Mix.apply_two
#print axioms P13.Mix.complete
#print axioms P13.Mix.inv_iff
#print axioms P13.Mix.disp_count
#print axioms P13.Mix.mem_mix
#print axioms P13.Mix.lang_eq
#print axioms P13.Mix.fan_le
#print axioms P13.Mix.rank_le
#print axioms P13.Mix.trim
#print axioms P13.Mix.rules_finite
#print axioms P13.Mix.mix_promise
#print axioms P13.Mix.mix_target
