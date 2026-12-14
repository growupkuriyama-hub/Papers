import P13.PhysicalFirstExitLink
import P13.PhysicalTableRead.TwoTrackMultiplyAdd
import P13.PackedOrdinalArithmetic

/-! One fixed physical Horner program serializes the source control,
two head addresses, and packed work word into the exact configuration
ordinal. The three arithmetic commands share a bank and neither
resize it nor receive numerical arguments via their finite control. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev PackSize := 3*Wide.size 8
abbrev PackRankSize := PackSize+(PackSize+PackSize)

def packInput : Driver 8 3 1 := multiplyAdd 0 1 2 3
def packWorkHead : Driver 8 3 1 := multiplyAdd 0 3 4 5
def packWord : Driver 8 3 1 := multiplyAdd 0 5 6 7

def packRankTail : Source (PackSize+PackSize) 1 :=
  link (drive packWorkHead) (drive packWord) (nodeExit multiplyDone) (fun _ => (drive packWord).initial)

def packRankProgram : Source PackRankSize 1 :=
  link (drive packInput) packRankTail (nodeExit multiplyDone) (fun _ => packRankTail.initial)

def packRankExit : Fin PackRankSize→Bool :=
  secondExit (secondExit (nodeExit multiplyDone))

private theorem packPiece {n : ℕ} (counter base acc : Fin 8)
    (h₁ : (0 : Fin 8)≠counter) (h₂ : (0 : Fin 8)≠acc) (h₃ : counter≠acc)
    (h₄ : base≠counter) (h₅ : base≠acc) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (w : List (Row 8))
    (hZero : value (column 0 w)=0)
    (hFit : value (column acc w)+value (column counter w)*value (column base w)<2^w.length)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+8*w.length)=marker) :
    let D := multiplyAdd 0 counter base acc
    let L := (2*value (column counter w)+1)*(4*(8*w.length)+3)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤L ∧ BoundedTrace (drive D) x (b+1+8*w.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit multiplyDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 2 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      value (column acc out)=value (column acc w)+value (column counter w)*value (column base w) ∧
      (∀ p,p≠counter → p≠acc → column p out=column p w) ∧
      u b=marker ∧ u (b+1+8*w.length)=marker := by
  obtain ⟨out,hRun,hVal,hKeep⟩ := multiplyAdd_until 0 counter base acc h₁ h₂ h₃ h₄ h₅
    x i w _ rfl hZero hFit
  obtain ⟨as,u,hT,hS,hE,hRows,hFrame⟩ := hRun.replay b t hl hw hr
  rw [List.length_replicate] at hT
  have hRight : u (b+1+8*w.length)=marker :=
    (hFrame (b+1+8*w.length) (.inr (by change b+8*w.length < b+1+8*w.length; omega))).trans hr
  exact ⟨as,u,out,hT,hS,hE,hRows,hRun.live.width,hVal,hKeep,
    (hFrame b (.inl le_rfl)).trans hl,hRight⟩

private theorem packFirstRead {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_pack_rank {q n k : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 8)) (s : Fin q) (I : Fin (n+2))
    (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (h0 : value (column 0 ws)=0) (h1 : value (column 1 ws)=s.val)
    (h2 : value (column 2 ws)=n+2) (h3 : value (column 3 ws)=I.val)
    (h4 : value (column 4 ws)=k+1) (h5 : value (column 5 ws)=J.val)
    (h6 : value (column 6 ws)=2^(k+1)) (h7 : value (column 7 ws)=word.val+2)
    (hFits : (activeRank s I J word).val<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+8*ws.length)=marker) :
    let A := I.val+s.val*(n+2)
    let B := J.val+A*(k+1)
    let cap := b+1+8*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤4*((2*s.val+1)*(4*(8*ws.length)+3)+1+
        ((2*A+1)*(4*(8*ws.length)+3)+1+(2*B+1)*(4*(8*ws.length)+3))) ∧
      Within (compile packRankProgram) x (2*cap+1)
        (encode (mapConfig leftPC (driveStart packInput 0 i (b+1) t))) as ∧
      read (unboundedStep (compile packRankProgram) x)
        (encode (mapConfig leftPC (driveStart packInput 0 i (b+1) t))) as=
        encode (mapConfig rightPC (mapConfig rightPC (driveStart packWord 2 i (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 7 out)=(activeRank s I J word).val := by
  let A := I.val+s.val*(n+2)
  let B := J.val+A*(k+1)
  have hRank : word.val+2+B*2^(k+1)=(activeRank s I J word).val := by
    rw [activeRank_value]
    dsimp [A,B]
    ring
  have hFitB : B<2^ws.length := by
    have hB : B≤B*2^(k+1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hV : B*2^(k+1)≤word.val+2+B*2^(k+1) := Nat.le_add_left _ _
    exact ((hB.trans hV).trans_lt (hRank.symm ▸ hFits))
  have hFitA : A<2^ws.length := by
    have hA : A≤A*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (hA.trans (Nat.le_add_left _ _)).trans_lt hFitB
  obtain ⟨as,t₁,u₁,hT₁,hS₁,hE₁,hRows₁,hL₁,hA,hKeep₁,hLeft₁,hRight₁⟩ :=
    packPiece 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) x i b t ws
      h0 (by rw [h1,h2,h3]; exact hFitA) hl hw hr
  rw [h1,h2,h3] at hA
  have hRA : t₁ (b+1+8*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  obtain ⟨bs,t₂,u₂,hT₂,hS₂,hE₂,hRows₂,hL₂,hB,hKeep₂,hLeft₂,hRight₂⟩ :=
    packPiece 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) x i b t₁ u₁
      (by rw [hKeep₁ 0 (by decide) (by decide),h0])
      (by rw [hA,hKeep₁ 4 (by decide) (by decide),hKeep₁ 5 (by decide) (by decide),h4,h5,hL₁]; exact hFitB)
      hLeft₁ hRows₁ hRA
  have hWidth₂ : u₂.length=ws.length := hL₂.trans hL₁
  rw [hA,hKeep₁ 4 (by decide) (by decide),hKeep₁ 5 (by decide) (by decide),h4,h5] at hB
  have hRB : t₂ (b+1+8*u₂.length)=marker := by rw [hL₂]; exact hRight₂
  have hKeep₂' (p : Fin 8) (a : p≠1) (c : p≠3) (d : p≠5) :
      column p u₂=column p ws := (hKeep₂ p c d).trans (hKeep₁ p a c)
  obtain ⟨cs,u,out,hT₃,hS₃,hE₃,hRows₃,hL₃,hVal,hKeep₃,_,_⟩ :=
    packPiece 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) x i b t₂ u₂
      (by rw [hKeep₂' 0 (by decide) (by decide) (by decide),h0])
      (by rw [hB,hKeep₂' 6 (by decide) (by decide) (by decide),h6,
              hKeep₂' 7 (by decide) (by decide) (by decide),h7,hWidth₂,hRank]; exact hFits)
      hLeft₂ hRows₂ hRB
  rw [h1] at hT₁
  rw [hA,hL₁] at hT₂
  rw [hB,hWidth₂] at hT₃
  rw [hL₁] at hS₂
  rw [hWidth₂] at hS₃
  rw [hB,hKeep₂' 6 (by decide) (by decide) (by decide),h6,
    hKeep₂' 7 (by decide) (by decide) (by decide),h7,hRank] at hVal
  let resume₂ := fun (_ : Fin PackSize) => (drive packWord).initial
  have hRet₂ : resumeConfig resume₂ (driveStart packWorkHead 2 i (b+1) t₂) =
      driveStart packWord 0 i (b+1) t₂ := rfl
  obtain ⟨hTail,_⟩ := hE₂.chain_bounded (drive packWorkHead) (drive packWord)
    (nodeExit multiplyDone) resume₂ x (0 : Fin 1) hS₂ (hRet₂.symm ▸ hS₃)
  let resume₁ := fun (_ : Fin PackSize) => packRankTail.initial
  have hRet₁ : resumeConfig resume₁ (driveStart packInput 2 i (b+1) t₁) =
      mapConfig leftPC (driveStart packWorkHead 0 i (b+1) t₁) := rfl
  obtain ⟨hTotal,_⟩ := hE₁.chain_bounded (drive packInput) packRankTail
    (nodeExit multiplyDone) resume₁ x (0 : Fin 1) hS₁ (hRet₁.symm ▸ hTail)
  have hTailExit := linked_first_exit (drive packWorkHead) (drive packWord)
    (nodeExit multiplyDone) (nodeExit multiplyDone) resume₂ x (0 : Fin 1) hE₂ (hRet₂.symm ▸ hE₃)
  have hJointExit := linked_first_exit (drive packInput) packRankTail
    (nodeExit multiplyDone) (secondExit (nodeExit multiplyDone)) resume₁ x (0 : Fin 1) hE₁
    (hRet₁.symm ▸ hTailExit)
  refine ⟨expand (as++0::(bs++0::cs)),u,out,?_,hTotal.expand,?_,hRows₃,hL₃.trans hWidth₂,hVal⟩
  · rw [Counter.expand_length,List.length_append,List.length_cons,List.length_append,List.length_cons]
    apply Nat.mul_le_mul_left
    dsimp only [A,B]
    omega
  · rw [read_expand]
    exact congrArg encode (packFirstRead hJointExit)

end P13.Diagnostics.Indexed.PhysicalAdapter
