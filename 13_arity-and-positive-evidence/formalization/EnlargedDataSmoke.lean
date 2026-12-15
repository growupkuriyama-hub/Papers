import P13.EnlargedData

open P13.EnlargedData

-- A three-cycle distinguishes inverse images from forward images:
-- the added singleton is [2], not [1].
private def rotate (a : Fin 3) : Fin 3 := ⟨(a.val + 1) % 3, by omega⟩

example : enlarge [0, 1, 2] (List.map rotate) (fun _ => true)
    [[0], [0]] = [[0], [2]] := by decide

-- Strictly smaller image cost when different words share a representative.
example :
    cost (image (List.map (fun _ : Bool => false)) [[false], [true]]) <
      cost [[false], [true]] := by decide

#print axioms P13.EnlargedData.mem_enlarge
#print axioms P13.EnlargedData.nodup_image
#print axioms P13.EnlargedData.enlarged_data
#print axioms P13.EnlargedData.enlarge_ext
