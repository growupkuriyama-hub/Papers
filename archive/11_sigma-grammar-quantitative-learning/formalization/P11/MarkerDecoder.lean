import P11.TreeMarkers

namespace P11.GroundTrees.MarkerDecoder

/-- Tree with explicit unary entry/exit nodes. Terminal names here are
    unencoded; erasure uses the even terminal codes of TreeCuts. -/
inductive Marked where
  | term (label : Nat) (children : List Marked)
  | param (slot : Nat)
  | entry (operand : Nat) (body : Marked)
  | exit (operand slot : Nat) (argument : Marked)

mutual
  inductive Template where
    | term (label : Nat) (children : List Template)
    | param (slot : Nat)
    | call (operand : Nat) (body : Body)

  inductive Body where
    | term (label : Nat) (children : List Body)
    | slot (j : Nat) (argument : Template)
end

mutual
  /-- In the template, an entry opens exactly one operand region. -/
  def parse : Marked → Option Template
    | .param i => some (.param i)
    | .term f ts => (parseForest ts).map (.term f)
    | .entry i t => (parseBody i t).map (.call i)
    | .exit .. => none
  def parseForest : List Marked → Option (List Template)
    | [] => some []
    | t :: ts => do
      let a ← parse t
      let b ← parseForest ts
      return a :: b
  /-- Inside an operand, only terminals and exits belonging to that
      operand are allowed. The exit child returns to template mode. -/
  def parseBody (owner : Nat) : Marked → Option Body
    | .term f ts => (parseBodyForest owner ts).map (.term f)
    | .exit i j t => if i = owner then (parse t).map (.slot j) else none
    | _ => none
  def parseBodyForest (owner : Nat) : List Marked → Option (List Body)
    | [] => some []
    | t :: ts => do
      let a ← parseBody owner t
      let b ← parseBodyForest owner ts
      return a :: b
end

mutual
  def encode : Template → Marked
    | .term f ts => .term f (encodeForest ts)
    | .param i => .param i
    | .call i b => .entry i (encodeBody i b)
  def encodeForest : List Template → List Marked
    | [] => []
    | t :: ts => encode t :: encodeForest ts
  def encodeBody (owner : Nat) : Body → Marked
    | .term f ts => .term f (encodeBodyForest owner ts)
    | .slot j t => .exit owner j (encode t)
  def encodeBodyForest (owner : Nat) : List Body → List Marked
    | [] => []
    | t :: ts => encodeBody owner t :: encodeBodyForest owner ts
end

mutual
  theorem parse_encode : ∀ t : Template, parse (encode t) = some t
    | .term f ts => by simp [encode,parse,parseForest_encode ts]
    | .param _ => rfl
    | .call i b => by simp [encode,parse,parseBody_encode i b]
  theorem parseForest_encode : ∀ ts : List Template, parseForest (encodeForest ts) = some ts
    | [] => rfl
    | t :: ts => by simp [encodeForest,parseForest,parse_encode t,parseForest_encode ts]
  theorem parseBody_encode : ∀ i (b : Body), parseBody i (encodeBody i b) = some b
    | i, .term f ts => by simp [encodeBody,parseBody,parseBodyForest_encode i ts]
    | _, .slot _ t => by simp [encodeBody,parseBody,parse_encode t]
  theorem parseBodyForest_encode : ∀ i (ts : List Body),
      parseBodyForest i (encodeBodyForest i ts) = some ts
    | _, [] => rfl
    | i, t :: ts => by
      simp [encodeBodyForest,parseBodyForest,parseBody_encode i t,parseBodyForest_encode i ts]
end

mutual
  theorem encode_of_parse : ∀ (s : Marked) (t : Template), parse s = some t → encode t = s
    | .param _, t, h => by simp [parse] at h; subst t; rfl
    | .exit .., _, h => by simp [parse] at h
    | .term f ss, t, h => by
      cases hs : parseForest ss with
      | none => simp [parse,hs] at h
      | some ts =>
        have e : Template.term f ts = t := by simpa [parse,hs] using h
        subst t
        simp [encode,encodeForest_of_parse ss ts hs]
    | .entry i s, t, h => by
      cases hs : parseBody i s with
      | none => simp [parse,hs] at h
      | some b =>
        have e : Template.call i b = t := by simpa [parse,hs] using h
        subst t
        simp [encode,encodeBody_of_parse i s b hs]
  theorem encodeForest_of_parse : ∀ (ss : List Marked) (ts : List Template),
      parseForest ss = some ts → encodeForest ts = ss
    | [], ts, h => by simp [parseForest] at h; subst ts; rfl
    | s :: ss, ts, h => by
      cases a : parse s with
      | none => simp [parseForest,a] at h
      | some t =>
        cases b : parseForest ss with
        | none => simp [parseForest,a,b] at h
        | some us =>
          have e : t :: us = ts := by simpa [parseForest,a,b] using h
          subst ts
          simp [encodeForest,encode_of_parse s t a,encodeForest_of_parse ss us b]
  theorem encodeBody_of_parse : ∀ i (s : Marked) (b : Body),
      parseBody i s = some b → encodeBody i b = s
    | _, .param _, _, h => by simp [parseBody] at h
    | _, .entry .., _, h => by simp [parseBody] at h
    | i, .exit o j s, b, h => by
      by_cases he : o = i
      · subst o
        cases hs : parse s with
        | none => simp [parseBody,hs] at h
        | some t =>
          have e : Body.slot j t = b := by simpa [parseBody,hs] using h
          subst b
          simp [encodeBody,encode_of_parse s t hs]
      · simp [parseBody,he] at h
    | i, .term f ss, b, h => by
      cases hs : parseBodyForest i ss with
      | none => simp [parseBody,hs] at h
      | some ts =>
        have e : Body.term f ts = b := by simpa [parseBody,hs] using h
        subst b
        simp [encodeBody,encodeBodyForest_of_parse i ss ts hs]
  theorem encodeBodyForest_of_parse : ∀ i (ss : List Marked) (ts : List Body),
      parseBodyForest i ss = some ts → encodeBodyForest i ts = ss
    | _, [], ts, h => by simp [parseBodyForest] at h; subst ts; rfl
    | i, s :: ss, ts, h => by
      cases a : parseBody i s with
      | none => simp [parseBodyForest,a] at h
      | some t =>
        cases b : parseBodyForest i ss with
        | none => simp [parseBodyForest,a,b] at h
        | some us =>
          have e : t :: us = ts := by simpa [parseBodyForest,a,b] using h
          subst ts
          simp [encodeBodyForest,encodeBody_of_parse i s t a,encodeBodyForest_of_parse i ss us b]
end

theorem parse_iff (s : Marked) (t : Template) :
    parse s = some t ↔ encode t = s :=
  ⟨encode_of_parse s t, fun h => h ▸ parse_encode t⟩

end P11.GroundTrees.MarkerDecoder
