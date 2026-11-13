(** Regressions checked against the pinned scanner/record source:
    Scan/Naive.lean object/line loops, Scan/Fast.lean unescape, and
    ExportC.lean validation/lookup ordering and streaming size checks.
    These concrete checks do not replace universal scanner correspondence. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ExportLocated.
Import ListNotations ScanTypes.
Open Scope string_scope.
Module ExportFidelityTests.

Example duplicate_precedes_malformed_value:
  Scan.scanRecord(bytes "{""ie"":1,""ie"":false,""bvar"":0}")=
    err duplicateKey(bytes """ie"":false,""bvar"":0}").
Proof. vm_compute;reflexivity. Qed.
Example duplicate_location:
  ExportLocated.line StateD_init 2(bytes "{""ie"":1,""ie"":false,""bvar"":0}")=
    inl(ExportLocated.Located 2(Some 8)
      (ExportC.ScanFailure duplicateKey(bytes """ie"":false,""bvar"":0}"))).
Proof. vm_compute;reflexivity. Qed.
Example invalid_utf8_without_escape:
  Scan.naiveStr[34;192;128;34]=err badUtf8[34;192;128;34].
Proof. vm_compute;reflexivity. Qed.
Example invalid_utf8_with_escape:
  Scan.naiveStr[34;92;110;192;128;34]=err badEscape[34;92;110;192;128;34].
Proof. vm_compute;reflexivity. Qed.
Example lone_high_surrogate:
  Scan.naiveStr(bytes """\uD800""")=ok[239;191;189][].
Proof. vm_compute;reflexivity. Qed.
Example high_surrogate_noncontinuation:
  Scan.naiveStr(bytes """\uD800\u0041""")=ok[239;191;189;65][].
Proof. vm_compute;reflexivity. Qed.
Example escaped_newline_stays_inside_string:
  Scan.naiveStr[34;92;110;34]=ok[10][].
Proof. vm_compute;reflexivity. Qed.
Example raw_newline_stops_string:
  Scan.naiveStr[34;10;34]=err expectedString[34;10;34].
Proof. vm_compute;reflexivity. Qed.
Example metadata_does_not_validate_string_utf8:
  Scan.scanRecord(bytes "{""meta"":{""x"":"""++[255]++bytes """}}")=ok LRHeader[].
Proof. vm_compute;reflexivity. Qed.
Example metadata_balances_depth_not_bracket_kind:
  Scan.scanRecord(bytes "{""meta"":{]}")=ok LRHeader[].
Proof. vm_compute;reflexivity. Qed.
Example name_reference_precedes_rebinding:
  ExportC.applyLine StateD_init(LRName 0(NRStr 99[]))=
    inl(ExportC.ParseFailure(ExportC.Undefined ExportC.Names 99)).
Proof. vm_compute;reflexivity. Qed.
Example level_rebinding_precedes_reference:
  ExportC.applyLine StateD_init(LRLevel 0(LRSucc 99))=
    inl(ExportC.ParseFailure(ExportC.Rebound ExportC.Levels 0)).
Proof. vm_compute;reflexivity. Qed.
Definition typeRecord unsafe np nested:=
  mkIndTypeRec(mkCVRec 0[]0)[]false false unsafe 0 nested np.
Definition oneSort:=mkStateD(st_names StateD_init)(st_levels StateD_init)[(0,ESort LZero)][].
Definition wrongRec:=mkIndRecRec(mkCVRec 0[]0)false false 0 99 99 0[].
Example unsafe_inductive_precedes_missing_type:
  ExportC.validateInd(ExportC.stateLk StateD_init)[typeRecord true 0 0][][]=
    inl(ExportC.Declined ExportC.UnsafeInductive).
Proof. vm_compute;reflexivity. Qed.
Example parameter_disagreement_precedes_missing_type:
  ExportC.validateInd(ExportC.stateLk StateD_init)[typeRecord false 0 0;typeRecord false 1 0][][]=
    inl(ExportC.Declined ExportC.DisagreeingParameters).
Proof. vm_compute;reflexivity. Qed.
Example nested_metadata_skips_redundant_recursor_counts:
  ExportC.validateInd(ExportC.stateLk oneSort)[typeRecord false 0 1][][wrongRec]=inr([],0).
Proof. vm_compute;reflexivity. Qed.
Example ordinary_metadata_checks_redundant_recursor_counts:
  ExportC.validateInd(ExportC.stateLk oneSort)[typeRecord false 0 0][][wrongRec]=
    inl(ExportC.Invalid(ExportC.RecursorMotives NAnon 99 1)).
Proof. vm_compute;reflexivity. Qed.
Example size_threshold_is_inclusive:
  ExportLocated.parseChunksAt 2[[10;10]]=inl ExportLocated.SizeFailure.
Proof. vm_compute;reflexivity. Qed.
Example previous_parser_omits_size_guard:
  ExportC.parseChunks[[10;10]]=inr StateD_init.
Proof. vm_compute;reflexivity. Qed.
Example malformed_complete_line_precedes_later_size:
  ExportLocated.parseChunksAt 4[[123;10];[10;10]]=
    inl(ExportLocated.Located 1(Some 1)(ExportC.ScanFailure expectedComma[])).
Proof. vm_compute;reflexivity. Qed.
Example incomplete_line_defers_to_next_chunk_size:
  ExportLocated.parseChunksAt 4[[123];[10;10;10]]=inl ExportLocated.SizeFailure.
Proof. vm_compute;reflexivity. Qed.
Example empty_middle_chunk_does_not_end_stream:
  ExportLocated.parseChunksAt 64[bytes "{""ie"":0,""sort"":";[];bytes "0}"]=
    inr oneSort.
Proof. vm_compute;reflexivity. Qed.
End ExportFidelityTests.
