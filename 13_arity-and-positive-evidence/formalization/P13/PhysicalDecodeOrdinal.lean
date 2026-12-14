import P13.PhysicalUnpackRank
import P13.PhysicalRankKind

/-! Branch on the numeric configuration already on the tape.
Terminal codes return unchanged; live codes run the linked
three-radix decoder. The caller receives the kind as a control flag. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def kindCode : RankKind→Fin 3
  | .accepting => 0
  | .rejecting => 1
  | .active => 2

def codeKind (p : Fin 3) : RankKind :=
  if p=0 then .accepting else if p=1 then .rejecting else .active

theorem kind_roundtrip (k : RankKind) : codeKind (kindCode k)=k := by cases k <;> rfl

abbrev DecodeBodySize := 2+UnpackRankSize
abbrev DecodeOrdinalSize := HeadEqualSize 10+3*DecodeBodySize

def decodeLive : Source DecodeBodySize 1 :=
  link (fixedAdvance 1) unpackRank advanceExit (fun _ => unpackRank.initial)

def kindHandler (p : Fin 3) : Source DecodeBodySize 1 :=
  match codeKind p with
  | .active => decodeLive
  | _ => ⟨leftPC 0,fun pc _ bit _ => .next pc bit .stay .stay⟩

def kindExit (p : Fin 3) : Fin DecodeBodySize→Bool :=
  match codeKind p with
  | .active => secondExit unpackRankExit
  | _ => fun _ => true

def kindFrame : Source (3*DecodeBodySize) 1 := frameSource kindHandler 0

def resumeKind (p : Fin (HeadEqualSize 10)) : Fin (3*DecodeBodySize) :=
  let k := kindCode (rankKindPC p)
  framePC k (kindHandler k).initial

def decodeOrdinal : Source DecodeOrdinalSize 1 :=
  link (compareRankKind (9 : Fin 10) 0 2) kindFrame compareHeadExit resumeKind

def decodeOrdinalExit : Fin DecodeOrdinalSize→Bool := secondExit (frameExit kindExit)

def decodeOrdinalStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config DecodeOrdinalSize n :=
  mapConfig leftPC (mapConfig leftPC (Wide.active (ready (9 : Fin 10) false) i (b+1) t))

def kindStart {n : ℕ} (k : RankKind) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config DecodeBodySize n :=
  some (some ((kindHandler (kindCode k)).initial,i,b,t))

def decodeOrdinalEnd {n : ℕ} (k : RankKind) (p : Config DecodeBodySize n) : Config DecodeOrdinalSize n :=
  mapConfig rightPC (mapConfig (framePC (kindCode k)) p)

theorem kind_resume_exact {n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig resumeKind (compareHeadOutcome f g i b t)=
      mapConfig (framePC (kindCode (caseKind f g))) (kindStart (caseKind f g) i b t) := by
  have h := rank_kind_return (C:=10) f g i b t
  have h' : rankKindPC (rightPC (framePC (finTwoEquiv.symm f)
      (rightPC ((Wide.codec 10).symm (done g)))))=caseKind f g := h
  simp [resumeConfig,mapConfig,resumeKind,compareHeadOutcome,Wide.active,kindStart,h']

theorem ordinal_case_link {n B : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t u : ℕ→Symbol)
    (f g : Bool) {as bs : List (Fin 1)} {z : Config DecodeBodySize n}
    (hS : BoundedTrace (compareRankKind (9 : Fin 10) 0 2) x B
      (mapConfig leftPC (Wide.active (ready (9 : Fin 10) false) i (b+1) t)) as)
    (hE : FirstExit (compareRankKind (9 : Fin 10) 0 2) x compareHeadExit
      (mapConfig leftPC (Wide.active (ready (9 : Fin 10) false) i (b+1) t)) as (compareHeadOutcome f g i b u))
    (hBS : BoundedTrace (kindHandler (kindCode (caseKind f g))) x B (kindStart (caseKind f g) i b u) bs)
    (hBE : FirstExit (kindHandler (kindCode (caseKind f g))) x (kindExit (kindCode (caseKind f g)))
      (kindStart (caseKind f g) i b u) bs z) :
    BoundedTrace decodeOrdinal x B (decodeOrdinalStart i b t) (as++0::bs) ∧
      FirstExit decodeOrdinal x decodeOrdinalExit (decodeOrdinalStart i b t) (as++0::bs)
        (decodeOrdinalEnd (caseKind f g) z) := by
  let tag := kindCode (caseKind f g)
  have hReturn := kind_resume_exact f g i b u
  have hRight := frameBounded kindHandler 0 tag x hBS
  have hRightE := frameFirstExit kindHandler 0 tag x kindExit hBE
  obtain ⟨hAll,_⟩ := hE.chain_bounded (compareRankKind (9 : Fin 10) 0 2) kindFrame
    compareHeadExit resumeKind x (0 : Fin 1) hS (hReturn.symm ▸ hRight)
  have hAllE := linked_first_exit (compareRankKind (9 : Fin 10) 0 2) kindFrame compareHeadExit
    (frameExit kindExit) resumeKind x (0 : Fin 1) hE (hReturn.symm ▸ hRightE)
  exact ⟨hAll,hAllE⟩

theorem active_ordinal_case {q n k : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 10)) (s : Fin q) (I : Fin (n+2))
    (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (hZero : value (column 9 ws)=0) (hOne : value (column 0 ws)=1) (hTwo : value (column 1 ws)=2)
    (hOrdinal : value (column 2 ws)=(activeRank s I J word).val)
    (hW : value (column 3 ws)=2^(k+1)) (hJ : value (column 4 ws)=k+1) (hI : value (column 5 ws)=n+2)
    (h6 : value (column 6 ws)=0) (h7 : value (column 7 ws)=0) (h8 : value (column 8 ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+10*ws.length)=marker) :
    let raw := (activeRank s I J word).val-2
    let r₁ := raw/2^(k+1)
    let r₂ := r₁/(k+1)
    let cap := b+1+10*ws.length
    let unpackTime := (4*(10*ws.length)+2)+3+
      ((4*r₁+2)*(4*(10*ws.length)+3)+1+
        ((4*r₂+2)*(4*(10*ws.length)+3)+1+(4*s.val+2)*(4*(10*ws.length)+3)))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 10)),
      as.length≤(2*(4*(10*ws.length)+2)+3)+3+unpackTime ∧
      BoundedTrace decodeOrdinal x cap (decodeOrdinalStart i b t) as ∧
      FirstExit decodeOrdinal x decodeOrdinalExit (decodeOrdinalStart i b t) as
        (decodeOrdinalEnd .active (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (mapConfig rightPC (mapConfig rightPC (driveStart unpackInputHead 4 i (b+1) u))))))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column 2 out)=word.val ∧
      value (column 6 out)=J.val ∧ value (column 7 out)=I.val ∧ value (column 8 out)=s.val := by
  let cap := b+1+10*ws.length
  have hPos : 2≤value (column 2 ws) := by rw [hOrdinal,activeRank_value]; omega
  obtain ⟨as,hA,hAS,hAE⟩ := compare_head_first (9 : Fin 10) 2 0 2 x i b t ws hl hw hr
  have hF : decide (value (column 9 ws)≠value (column 2 ws))=true := by rw [hZero]; simp; omega
  have hG : decide (value (column 0 ws)≠value (column 2 ws))=true := by rw [hOne]; simp; omega
  rw [hF,hG] at hAE
  obtain ⟨bs,u,out,hB,hBS,hBE,hR,hLen,hWord,hWork,hInput,hState⟩ :=
    unpack_active_rank_first x i b t ws s I J word hOne hTwo hOrdinal hW hJ hI h6 h7 h8 hl hw hr
  obtain ⟨hGo,hGoS⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  let up := fun (_ : Fin 2) => unpackRank.initial
  have hUp : resumeConfig up (advanceAt (Fin.last 1) i (b+1) t)=
      mapConfig leftPC (Wide.active (ready (1 : Fin 10) false) i (b+1) t) := rfl
  obtain ⟨hLive,_⟩ := hGo.chain_bounded (fixedAdvance 1) unpackRank advanceExit up x (0 : Fin 1)
    (hGoS.mono (l:=cap) (by dsimp [cap]; omega)) (hUp.symm ▸ hBS)
  have hLiveE := linked_first_exit (fixedAdvance 1) unpackRank advanceExit unpackRankExit up
    x (0 : Fin 1) hGo (hUp.symm ▸ hBE)
  obtain ⟨hTotal,hTotalE⟩ := ordinal_case_link x i b t t true true hAS hAE hLive hLiveE
  refine ⟨as++0::(0::0::bs),u,out,?_,hTotal,hTotalE,hR,hLen,hWord,hWork,hInput,hState⟩
  simp only [List.length_append,List.length_cons]
  omega

theorem terminal_ordinal_case {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 10))
    (hZero : value (column 9 ws)=0) (hOne : value (column 0 ws)=1)
    (hOrdinal : value (column 2 ws)<2)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+10*ws.length)=marker) :
    let cap := b+1+10*ws.length
    let k := ordinalKind (value (column 2 ws))
    ∃ as : List (Fin 1), as.length≤(2*(4*(10*ws.length)+2)+3)+1 ∧
      BoundedTrace decodeOrdinal x cap (decodeOrdinalStart i b t) as ∧
      FirstExit decodeOrdinal x decodeOrdinalExit (decodeOrdinalStart i b t) as
        (decodeOrdinalEnd k (kindStart k i b t)) := by
  let f := decide (value (column 9 ws)≠value (column 2 ws))
  let g := decide (value (column 0 ws)≠value (column 2 ws))
  let cap := b+1+10*ws.length
  obtain ⟨as,hA,hAS,hAE⟩ := compare_head_first (9 : Fin 10) 2 0 2 x i b t ws hl hw hr
  have hKind : caseKind f g=ordinalKind (value (column 2 ws)) := by
    dsimp [f,g]
    rw [hZero,hOne]
    by_cases he : value (column 2 ws)=0
    · rw [he]; rfl
    · have he' : value (column 2 ws)=1 := by omega
      rw [he']; rfl
  have hNo : caseKind f g=.accepting ∨ caseKind f g=.rejecting := by
    rw [hKind]
    by_cases he : value (column 2 ws)=0
    · left; rw [he]; rfl
    · right
      have he' : value (column 2 ws)=1 := by omega
      rw [he']; rfl
  have hS : BoundedTrace (kindHandler (kindCode (caseKind f g))) x cap
      (kindStart (caseKind f g) i b t) [] := .nil (by change b≤cap; dsimp [cap]; omega)
  have hE : FirstExit (kindHandler (kindCode (caseKind f g))) x (kindExit (kindCode (caseKind f g)))
      (kindStart (caseKind f g) i b t) [] (kindStart (caseKind f g) i b t) := by
    apply FirstExit.done
    rcases hNo with h|h <;> rw [h] <;> rfl
  obtain ⟨hTotal,hTotalE⟩ := ordinal_case_link x i b t t f g hAS hAE hS hE
  rw [hKind] at hTotalE
  exact ⟨as++[0],by simpa only [List.length_append,List.length_cons,List.length_nil] using
    (Nat.add_le_add_right hA 1),hTotal,hTotalE⟩

theorem compile_named_exit {q c n B : ℕ} {M : Source q c} {x : Fin n→Bool}
    {g : Fin q→Bool} {p u : Config q n} {as : List (Fin c)}
    (hS : BoundedTrace M x B p as) (hE : FirstExit M x g p as u) :
    Within (compile M) x (2*B+1) (encode p) (expand as) ∧
      read (unboundedStep (compile M) x) (encode p) (expand as)=encode u := by
  refine ⟨hS.expand,?_⟩
  rw [read_expand]
  apply congrArg encode
  clear hS
  induction hE with
  | done => rfl
  | more _ _ ih => exact ih

end P13.Diagnostics.Indexed.PhysicalAdapter
