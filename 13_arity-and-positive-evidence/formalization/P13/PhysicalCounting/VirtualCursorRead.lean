import P13.PhysicalCounting.VirtualCursorCell
import P13.PhysicalCounting.StaticBankConstants

/-! Read the virtual input symbol only after finishing a replay.
The right end is recognised by equality with the emitted length,
not by an unbounded search or a default value for a missing bit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value symbolPC)

def loadConstant (dst : Fin 128) (n : ℕ) : AlignedRoutine :=
  alignedBankPhase (bankPlan (setBankConstant dst n))

theorem load_constant_first {N : ℕ} (dst : Fin 128) (n : ℕ)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hd : initZero≠dst) (h0 : bankNumbers ws initZero=0) (hFit : n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ v out d, AlignedRun (loadConstant dst n) x i (b+1) (b+1+128*ws.length) d t v ∧
      Rows v (b+1) out ∧ out.length=ws.length ∧ v b=marker ∧ v (b+1+128*ws.length)=marker ∧
      bankNumbers out=Function.update (bankNumbers ws) dst n := by
  obtain ⟨v,out,d,hA,hw,hl,hv,hr,he⟩ :=
    aligned_bank_phase_first (P:=fun k a => bankPlanSafe k (setBankConstant dst n) a)
      (F:=bankPlanEffect (setBankConstant dst n)) (bank_plan_first (setBankConstant dst n))
      x i b t ws hL hRows hR (set_bank_constant_safe dst hd n ws.length _ h0 hFit)
  exact ⟨v,out,d,hA,hw,hl,hv,hr,he.trans (set_bank_constant_effect dst n _ h0)⟩

def cursorSymbolTree (L : CursorColumns) (head : Fin 128) : GuardTree 128 (Fin 4) :=
  .node [(head,initZero,true)] (.leaf (symbolPC .leftEnd))
    (.node [(L.target,L.count,true)] (.leaf (symbolPC .rightEnd))
      (.node [(L.latch,L.one,true)] (.leaf (symbolPC (.bit true))) (.leaf (symbolPC (.bit false)))))

def cursorSymbolCode (L : CursorColumns) (head dst : Fin 128) : AlignedRoutine :=
  (cursorSymbolTree L head).calls initZero (fun r => loadConstant dst r.val)

private theorem cursor_symbol_choice (L : CursorColumns) (head : Fin 128)
    (ws : List (Row 128)) (h : ℕ) (s : Cursor)
    (hHead : bankNumbers ws head=h) (hBank : L.Reads (bankNumbers ws) (h-1) s)
    (hMax : h≤s.count+1)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws L.one=1) :
    (cursorSymbolTree L head).select ws=symbolPC (s.inputSymbol h) := by
  obtain ⟨hTarget,hCount,hBit⟩ := hBank
  have hv : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
  have hr : h≠0 → (h-1=s.count ↔ ¬h≤s.count) := by omega
  by_cases hz : h=0
  · simp [cursorSymbolTree,GuardTree.select,registerTest,hv,hHead,h0,Cursor.inputSymbol,hz]
  · by_cases hi : h≤s.count
    · have he : h-1≠s.count := mt ((hr hz).mp) (not_not_intro hi)
      cases hf : s.hit.getD false <;>
        simp [cursorSymbolTree,GuardTree.select,registerTest,hv,hHead,h0,h1,hTarget,hCount,hBit,
          Cursor.inputSymbol,hz,hi,he,hf]
    · have he : h-1=s.count := (hr hz).mpr hi
      simp [cursorSymbolTree,GuardTree.select,registerTest,hv,hHead,h0,hTarget,hCount,
        Cursor.inputSymbol,hz,hi,he]

theorem cursor_symbol_code_first {N : ℕ} (L : CursorColumns) (head dst : Fin 128)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h : ℕ) (s : Cursor) (hHead : bankNumbers ws head=h) (hBank : L.Reads (bankNumbers ws) (h-1) s)
    (hMax : h≤s.count+1) (hWidth : 4≤2^ws.length)
    (hDst : initZero≠dst) (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws L.one=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ v out d, AlignedRun (cursorSymbolCode L head dst) x i (b+1) (b+1+128*ws.length) d t v ∧
      Rows v (b+1) out ∧ out.length=ws.length ∧ v b=marker ∧ v (b+1+128*ws.length)=marker ∧
      bankNumbers out=Function.update (bankNumbers ws) dst (symbolPC (s.inputSymbol h)).val := by
  let tag := (cursorSymbolTree L head).select ws
  obtain ⟨v,out,d,hA,hw,hle,hv,hr,he⟩ :=
    load_constant_first dst tag.val x i b t ws hDst h0 (tag.isLt.trans_le hWidth) hL hRows hR
  refine ⟨v,out,_,GuardTree.correct_one_trace (cursorSymbolTree L head) initZero
    (fun r => loadConstant dst r.val) (fun _ => d) x i b t v ws hL hRows hR hA,hw,hle,hv,hr,?_⟩
  rw [he,show tag=(cursorSymbolTree L head).select ws from rfl,cursor_symbol_choice L head ws h s hHead hBank hMax h0 h1]

theorem cursor_symbol_code_correct {N : ℕ} (L : CursorColumns) (head dst : Fin 128)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (out : List Bool) (j : Fin (out.length+2)) (s : Cursor)
    (hHead : bankNumbers ws head=j.val) (hSlots : L.Reads (bankNumbers ws) (j.val-1) s)
    (hReplay : s.matches (j.val-1) out) (hWidth : 4≤2^ws.length)
    (hDst : initZero≠dst) (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws L.one=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ v result d, AlignedRun (cursorSymbolCode L head dst) x i (b+1) (b+1+128*ws.length) d t v ∧
      Rows v (b+1) result ∧ result.length=ws.length ∧ v b=marker ∧ v (b+1+128*ws.length)=marker ∧
      bankNumbers result=Function.update (bankNumbers ws) dst (symbolPC (readInput (listInput out) j)).val := by
  have hMax : j.val≤s.count+1 := by have hj := j.isLt; have hc := hReplay.1; omega
  rw [←cursor_input_of_matches j hReplay]
  exact cursor_symbol_code_first L head dst x i b t ws j.val s hHead hSlots hMax hWidth hDst h0 h1 hL hRows hR

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
