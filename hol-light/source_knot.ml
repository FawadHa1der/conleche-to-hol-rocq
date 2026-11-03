(* Concrete six-slot recursion of the pinned core, including the eager lane
   and hereditary infer-only view. Soundness is proved separately. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_whnf_core;;
open Source_whnf_loop;;
open Source_defeq_body;;
let SOURCE_CORE_KNOT = new_recursive_definition num_RECURSION
 `(!mode wrap. source_coreKnot 0 mode wrap = MK_source_calls
    (\cheap env d e. source_fail SourceInternal SourceCoreWhnfLoopFuel)
    (\env d e. source_fail SourceInternal SourceCoreWhnfLoopFuel)
    (\env d e. source_fail SourceInternal SourceCoreWhnfLoopFuel)
    (\env d a b. source_fail SourceInternal SourceCoreWhnfLoopFuel)
    (\env d a b. source_fail SourceInternal SourceCoreWhnfLoopFuel)
    (\env d e. source_fail SourceInternal SourceCoreWhnfLoopFuel)) /\
  (!fuel mode wrap. source_coreKnot (SUC fuel) mode wrap = wrap (MK_source_calls
    (\cheap env d e. source_whnfCoreBody mode (source_coreKnot fuel mode wrap) env cheap d e)
    (\env d e. source_whnfBody (source_coreKnot fuel mode wrap) env d e)
    (\env d e. source_inferFullBody (source_coreKnot fuel mode wrap) env d e)
    (\env d a b. source_defeqBody mode (source_coreKnot fuel mode wrap) env d a b)
    (\env d a b. source_defeqBody (source_toEager mode) (source_coreKnot fuel (source_toEager mode) wrap) env d a b)
    (\env d e. source_inferOnlyBody (source_ioView (source_coreKnot fuel mode wrap)) env d e)))`;;
let SOURCE_PURE_KNOT = new_definition `source_pureKnot mode fuel = source_coreKnot fuel mode (\r:source_calls. r)`;;
let SOURCE_CHECK_FUEL = new_definition `source_checkFuel = 2 EXP 62`;;
let SOURCE_CORE = new_definition `source_core mode = source_pureKnot mode source_checkFuel`;;
let SOURCE_KNOT_EAGER_SLOT = prove
 (`!mode fuel env d a b. source_call_defeqe (source_pureKnot mode (SUC fuel)) env d a b =
    source_defeqBody (source_toEager mode) (source_pureKnot (source_toEager mode) fuel) env d a b`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_DEFEQE]);;
let SOURCE_KNOT_IO_SLOT = prove
 (`!mode fuel env d e. source_call_inferio (source_pureKnot mode (SUC fuel)) env d e =
    source_inferOnlyBody (source_ioView (source_pureKnot mode fuel)) env d e`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_INFERIO]);;
let SOURCE_KNOT_CORE_SLOT = prove
 (`!mode fuel cheap env d e. source_call_whnfcore (source_pureKnot mode (SUC fuel)) cheap env d e =
    source_whnfCoreBody mode (source_pureKnot mode fuel) env cheap d e`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNFCORE]);;
let SOURCE_KNOT_WHNF_SLOT = prove
 (`!mode fuel env d e. source_call_whnf (source_pureKnot mode (SUC fuel)) env d e =
    source_whnfBody (source_pureKnot mode fuel) env d e`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNF]);;
let SOURCE_KNOT_INFER_SLOT = prove
 (`!mode fuel env d e. source_call_infer (source_pureKnot mode (SUC fuel)) env d e =
    source_inferFullBody (source_pureKnot mode fuel) env d e`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_INFER]);;
let SOURCE_KNOT_DEFEQ_SLOT = prove
 (`!mode fuel env d a b. source_call_defeq (source_pureKnot mode (SUC fuel)) env d a b =
    source_defeqBody mode (source_pureKnot mode fuel) env d a b`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_DEFEQ]);;
let SOURCE_KNOT_IO_LET = prove
 (`!mode fuel env d A v b. source_call_inferio (source_pureKnot mode (SUC fuel)) env d (ELet A v b) =
    source_call_inferio (source_pureKnot mode fuel) env d (source_inst1 v 0 b)`,
  REWRITE_TAC[SOURCE_KNOT_IO_SLOT; SOURCE_BODY_IO_LET; SOURCE_IO_VIEW_INFER]);;
let SOURCE_KNOT_ZERO_NEVER_INFERS = prove
 (`!mode env d e ty. ~(source_call_infer (source_pureKnot mode 0) env d e = INR ty)`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_INFER; SOURCE_FAIL; distinctness "sum"]);;
let SOURCE_KNOT_ZERO_NEVER_ACCEPTS = prove
 (`!mode env d a b. ~(source_call_defeq (source_pureKnot mode 0) env d a b = INR T)`,
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_DEFEQ; SOURCE_FAIL; distinctness "sum"]);;
let SOURCE_KNOT_SORT = prove
 (`!mode fuel env d u. source_call_infer (source_pureKnot mode (SUC fuel)) env d (ESort u) = INR (ESort (LSucc u))`,
  REWRITE_TAC[SOURCE_KNOT_INFER_SLOT; SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY]);;
let source_knot_theorems = [
 "SOURCE_KNOT_EAGER_SLOT",SOURCE_KNOT_EAGER_SLOT;
 "SOURCE_KNOT_IO_SLOT",SOURCE_KNOT_IO_SLOT;
 "SOURCE_KNOT_CORE_SLOT",SOURCE_KNOT_CORE_SLOT;
 "SOURCE_KNOT_WHNF_SLOT",SOURCE_KNOT_WHNF_SLOT;
 "SOURCE_KNOT_INFER_SLOT",SOURCE_KNOT_INFER_SLOT;
 "SOURCE_KNOT_DEFEQ_SLOT",SOURCE_KNOT_DEFEQ_SLOT;
 "SOURCE_KNOT_IO_LET",SOURCE_KNOT_IO_LET;
 "SOURCE_KNOT_ZERO_NEVER_INFERS",SOURCE_KNOT_ZERO_NEVER_INFERS;
 "SOURCE_KNOT_ZERO_NEVER_ACCEPTS",SOURCE_KNOT_ZERO_NEVER_ACCEPTS;
 "SOURCE_KNOT_SORT",SOURCE_KNOT_SORT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE KNOT VERIFIED] %s\n%!" name) source_knot_theorems;;
