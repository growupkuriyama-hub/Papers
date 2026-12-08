import P10.ThreeTableCodes
import P10.ThreeCorpus.Exclusions

namespace P10.ThreeLower

theorem catalogCodes_in_range (l : List Batch) (n : Nat) (h : n ∈ catalogCodes l) :
    n < 19683 := by
  obtain ⟨b,_,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have hv := b.accepts_of_mem hr
  rw [accepts,Bool.and_eq_true] at hv
  exact of_decide_eq_true hv.1

theorem lowerCatalog_distinct_operations :
    ((catalogCodes lowerCatalog).map table).Nodup := by
  apply lowerCatalog_verified.1.map_on
  intro m hm n hn he
  exact table_injective_on_range (catalogCodes_in_range _ _ hm)
    (catalogCodes_in_range _ _ hn) he

theorem lowerCatalog_has_exact_support_kind (b : Batch) (hb : b ∈ lowerCatalog)
    (r : Nat) (hr : r ∈ b.rows) :
    HasConjunctiveContext (namedBinaryObserver (table (tableCode r))) ∧
      (HasAbsolute (table (tableCode r)) ↔ supportCode r=7) := by
  refine ⟨(b.sound r hr).1,?_⟩
  exact ⟨fun h => by
    by_contra hn
    exact (no_absolute_where_proper b hb r hr hn) h,
    fun hp => lowerCatalog_absolute b r hr hp⟩

end P10.ThreeLower
