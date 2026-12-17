import P11.CFGProductContext
import P11.CFGSliceRepresentativeTransport
import P11.CFGReachableTrim

/-! A marked raw constituent whose yield has length divisible by
the block width survives at the empty-buffer cell. Its exterior
may contain only erased letters; it need not emit a single token. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG LetterTransducer
variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

def emptyBuffer (D : ℕ) (pre tail : List A) (hD : 0 < D) : State D pre tail :=
  ⟨.body [],hD⟩

theorem aligned_focus {D : ℕ} (hD : 0 < D) (pre tail : List A)
    (l mid r : List (Block A D)) (c : ParseContext G X Y) (p : G.Parse X)
    (hl : c.prefixWord=pre++expand l) (hm : p.yield=expand mid)
    (hr : c.suffixWord=expand r++tail) (hn : mid ≠ []) (hY : Y ∈ G.initial) :
    let H := sliceGrammar G D pre tail
    let e := emptyBuffer D pre tail hD
    ∃ h : H.Reach (X,e,e), ∃ q : (trimReach H).Parse ⟨(X,e,e),h⟩, q.yield=mid := by
  dsimp only
  let F := transducer D pre tail
  let e := emptyBuffer D pre tail hD
  let init : State D pre tail := ⟨start pre,start_live D pre tail hD⟩
  let fin : State D pre tail := ⟨stop tail,stop_live D pre tail hD⟩
  have body (w : List (Block A D)) :
      Runs pre tail D (.body []) (expand w) w (.body []) :=
    make_body_run hD _ [] [] w hD hD (by simp)
  have pref : Runs pre tail D (start pre) pre [] (.body []) := by
    cases pre with
    | nil => exact .nil _
    | cons a xs => exact make_prefix_run (a::xs) (by simp)
  have hpre : Runs pre tail D (start pre) c.prefixWord l (.body []) := by
    rw [hl]
    simpa using pref.append (body l)
  have hsuf : Runs pre tail D (.body []) c.suffixWord r (stop tail) := by
    rw [hr]
    cases tail with
    | nil => simpa [stop] using body r
    | cons a xs =>
      exact make_body_to_suffix (b:=[]) (r:=[]) hD hD (by simp) (by simp) (by simp)
  have aligned {u v : State D pre tail} {w : List A} {o : List (Block A D)}
      (h : Runs pre tail D u.val w o v.val) : F.Run u w o v := by
    obtain ⟨_,h'⟩ := restore_run hD h u.property
    exact h'
  have lrun : F.Run init c.prefixWord l e := aligned hpre
  have rrun : F.Run e c.suffixWord r fin := aligned hsuf
  have mrun : F.Run e p.yield mid e := aligned (hm ▸ body mid)
  obtain ⟨d,_,_⟩ := Product.lift_context c lrun rrun
  obtain ⟨q,hq⟩ := Product.parse_complete p mrun hn
  have reach : (sliceGrammar G D pre tail).Reach (X,e,e) :=
    ⟨(Y,init,fin),⟨hY,rfl,rfl⟩,⟨d⟩⟩
  exact ⟨reach,q.restrictReach reach,by simpa using hq⟩

end P11.FixedTyping.AlignedBlocks
