(* Kernel-checked regressions for both total fallbacks of the pinned source's
   same-constant-head test. HOL tuple wildcards must not repeat one variable. *)
open Con_leche;;
open Source_delta;;
let SOURCE_SAME_HEADS_NONAPPLICATION = prove
 (`!n us ty. ~source_sameConstHeads(EConst n us)(EFVar 0 ty)`,
  REWRITE_TAC[SOURCE_SAME_CONST_HEADS]);;
let SOURCE_SAME_HEADS_MIXED = prove
 (`!n us ty a b. ~source_sameConstHeads(EApp(EFVar 0 ty)a)(EApp(EConst n us)b)`,
  REWRITE_TAC[SOURCE_SAME_CONST_HEADS;getAppFn]);;
let SOURCE_SAME_HEADS_NONCONSTANT = prove
 (`!A B a b. ~source_sameConstHeads(EApp(EFVar 0 A)a)(EApp(EFVar 1 B)b)`,
  REWRITE_TAC[SOURCE_SAME_CONST_HEADS;getAppFn]);;
let SOURCE_SAME_HEADS_DISTINCT = prove
 (`!n m us vs a b. ~(n=m) ==> ~source_sameConstHeads(EApp(EConst n us)a)(EApp(EConst m vs)b)`,
  REWRITE_TAC[SOURCE_SAME_CONST_HEADS;getAppFn]);;
let SOURCE_SAME_HEADS_NAME_ONLY = prove
 (`!n us vs a b. source_sameConstHeads(EApp(EConst n us)a)(EApp(EConst n vs)b)`,
  REWRITE_TAC[SOURCE_SAME_CONST_HEADS;getAppFn]);;
let source_head_tests = [
 "SOURCE_SAME_HEADS_NONAPPLICATION",SOURCE_SAME_HEADS_NONAPPLICATION;
 "SOURCE_SAME_HEADS_MIXED",SOURCE_SAME_HEADS_MIXED;
 "SOURCE_SAME_HEADS_NONCONSTANT",SOURCE_SAME_HEADS_NONCONSTANT;
 "SOURCE_SAME_HEADS_DISTINCT",SOURCE_SAME_HEADS_DISTINCT;
 "SOURCE_SAME_HEADS_NAME_ONLY",SOURCE_SAME_HEADS_NAME_ONLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HEAD TEST VERIFIED] %s\n%!" name)source_head_tests;;
