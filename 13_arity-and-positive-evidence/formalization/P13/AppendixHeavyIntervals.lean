import P13.AppendixBufferedCancellation

/-! Local-group interval replacement with a long unchanged buffer on
each side. A cap comparison may be made in a previously shortened
prefix, then the entire prefix may be restored. -/
namespace P13.AppendixHeavy

open P11.FixedTyping P13.AppendixSliding
variable {A S I H J : Type*} [Semigroup S] [Group H] [Fintype S]
variable {K : MinimalIdeal S} (R : P13.AppendixRees.Coordinates K I H J)

noncomputable def val (s : PosWord A →ₙ* S) (w : List A) : WithOne S :=
  extendTyping s (FreeMonoid.ofList w)

omit [Fintype S] in
theorem val_append (s : PosWord A →ₙ* S) (u v : List A) :
    val s (u++v)=val s u*val s v := map_mul (extendTyping s) (FreeMonoid.ofList u) (FreeMonoid.ofList v)

theorem long_val_ideal (s : PosWord A →ₙ* S) (hAll : ∀ e : S,e*e=e → e ∈ K.carrier)
    {w : List A} (hw : Fintype.card S ≤ w.length) :
    ∃ a ∈ K.carrier,val s w=(a : WithOne S) := by
  rw [val,lifted_word_product]
  obtain ⟨x,hx,hV⟩ := P13.AppendixIdeal.long_product_enters K hAll
    (w.map fun a => s (letter a)) (by simpa using hw)
  exact ⟨x,hx,hV.symm⟩

include R in
theorem replace_interval (s : PosWord A →ₙ* S) (i₀ : I) (j₀ : J) {e : S} (he : e*e=e)
    (hAll : ∀ e : S,e*e=e → e ∈ K.carrier)
    (p p' g x y d : List A) (hg : Fintype.card S ≤ g.length) (hd : Fintype.card S ≤ d.length)
    (hc : Corner.cap he (val s (p'++(g++x++d)))=Corner.cap he (val s (p'++(g++y++d)))) :
    val s (p++(g++x++d))=val s (p++(g++y++d)) := by
  obtain ⟨G,hG,hvG⟩ := long_val_ideal s hAll hg
  obtain ⟨D,hD,hvD⟩ := long_val_ideal s hAll hd
  have h := congrArg (fun x : Corner e => (x.val : WithOne S)) hc
  simp only [Corner.coe_cap,val_append,hvG,hvD] at h ⊢
  apply congrArg (fun t => val s p*t)
  exact P13.AppendixRees.cap_gap_cancel R i₀ j₀ hG hD e (val s p') _ _ (by simpa only [mul_assoc] using h)

end P13.AppendixHeavy
