import P13.SiteExactReplay

open P13.OneHole

private def source := "aabcaabca".toList
private def changeLetter (pick : Bool) : List Char := if pick then "XY".toList else ['b']
private def first : Padding Char := ⟨⟨2,3,changeLetter⟩,1,4,by decide,by decide,by decide⟩
private def second : Padding Char := ⟨⟨6,7,changeLetter⟩,5,8,by decide,by decide,by decide⟩
private def choices := [first,second]

-- Both raw replacements grow by one letter. The second padded
-- edit is still evaluated at its original, not shifted, offset.
example : renderEdits source (fun _ => true)
    (choices.map fun e => e.raw.pad source e.lo e.hi) 0 0 = "aaXYcaaXYca".toList := by
  rw [←render_padded_root source (fun _ => true) choices (by decide)]
  decide

-- Skipping the first site leaves its full padded spelling intact.
example : renderEdits source (fun i => decide (i=1))
    (choices.map fun e => e.raw.pad source e.lo e.hi) 0 0 = "aabcaaXYca".toList := by
  rw [←render_padded_root source (fun i => decide (i=1)) choices (by decide)]
  decide
