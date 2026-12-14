import P13.PhysicalCounting.FleischerJackParsedSerialWriter

open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape DiagnosticColumns

private def badWidth : DfaSourceFields := ⟨⟨1,1,2,[false,false,true]⟩,0⟩
private def badStart : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,1⟩
private def badCell : DfaSourceFields := ⟨⟨1,1,1,[true,true]⟩,0⟩
private def noAlphabet : DfaSourceFields := ⟨⟨1,0,1,[true]⟩,0⟩
private def badLength : DfaSourceFields := ⟨⟨1,1,1,[true]⟩,0⟩
private def d : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def final : Fin 1→Bool := fun _ => false

example : RawWriterWitness parsedSerialDfaWriter (encodeSourceFields badWidth) malformedFallbackBits :=
  invalid_numeric_on_parsed_serial_writer (parse_encode_source badWidth) (by decide)

example : RawWriterWitness parsedSerialDfaWriter (encodeSourceFields badStart) malformedFallbackBits :=
  invalid_numeric_on_parsed_serial_writer (parse_encode_source badStart) (by decide)

example : RawWriterWitness parsedSerialDfaWriter (encodeSourceFields badCell) malformedFallbackBits :=
  invalid_numeric_on_parsed_serial_writer (parse_encode_source badCell) (by decide)

example : RawWriterWitness parsedSerialDfaWriter (encodeSourceFields noAlphabet) malformedFallbackBits :=
  invalid_numeric_on_parsed_serial_writer (parse_encode_source noAlphabet) (by decide)

example : RawWriterWitness parsedSerialDfaWriter (encodeSourceFields badLength) malformedFallbackBits :=
  invalid_numeric_on_parsed_serial_writer (parse_encode_source badLength) (by decide)

example : RawWriterWitness parsedSerialDfaWriter (encodeDfaSource d 0 final)
    (encodeTableFooter (tableFooterOf (by decide : 0<fjStates 1) (FleischerJack.table d 0 final))) :=
  canonical_on_parsed_serial_writer d 0 final (by decide)
