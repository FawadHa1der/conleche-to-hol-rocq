(* Complete ConLeche cached-checker soundness and False-rejection capstones in HOL Light.
   Connects the actual two-phase cached byte pipeline (`source_actualCachedRunBytes` /
   `source_actualCachedCheckDecls`) directly to the replacement primitive set-theory
   foundation (`SetTheoryCore`), with unrestricted mutual/nested inductives, quotients,
   Nat pins, and exact 3 standard HOL Light axioms. *)
open Con_leche;;
open Checker_foundation;;
open Source_lambda;;
open Source_knot;;
open Source_fueled_run;;
open Source_anyfuel_prefix_step;;
open Source_anyfuel_initial;;
open Source_builtin_rejection;;
open Source_actual_cached_production;;
open Source_actual_cached_bytes;;
open Full_false;;

let SOURCE_FUELED_RUN_MEMBER_STEP = prove
 (`!ds mode pins fe out decl.
   source_fueledRun mode pins ds fe out /\ MEM decl ds ==>
   ?prefix before fuel after.
     source_fueledRun mode pins prefix fe before /\
     source_checkFullDecl(source_pureKnot mode fuel)pins before decl=INR after`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_fueledRun mode pins(CONS h t)fe out`) THEN
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `h:kdeclaration=decl` THENL
   [MAP_EVERY EXISTS_TAC[`[]:kdeclaration list`;`fe:source_full_env`;`fuel:num`;`mid:source_full_env`] THEN
    ASM_REWRITE_TAC[SOURCE_FUELED_RUN_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(decl:kdeclaration)t` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`mode:source_mode`;`pins:nat_pin_set list`;
    `mid:source_full_env`;`out:source_full_env`;`decl:kdeclaration`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:kdeclaration list`
    (X_CHOOSE_THEN `before:source_full_env`
      (X_CHOOSE_THEN `fuel2:num`(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`CONS(h:kdeclaration)prefix`;`before:source_full_env`;`fuel2:num`;`after:source_full_env`] THEN
  ASM_REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`mid:source_full_env`] THEN ASM_REWRITE_TAC[]);;

let SOURCE_ANYFUEL_INITIAL_FALSE_DECL = prove
 (`!S mode pins ds cv value out.
   SetTheory S /\ source_verifiedChecks mode /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_fueledRun mode pins ds source_fullEmpty out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`mode:source_mode`;`pins:nat_pin_set list`;
    `source_fullEmpty`;`out:source_full_env`;`DeclThm cv value`]SOURCE_FUELED_RUN_MEMBER_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:kdeclaration list`
    (X_CHOOSE_THEN `before:source_full_env`
      (X_CHOOSE_THEN `fuel:num`(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fueledRun mode pins(APPEND prefix[DeclThm cv value])source_fullEmpty after` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_PREFIX_EXTEND];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND prefix[DeclThm cv value]`;`S:st_ops`;`mode:source_mode`;
    `pins:nat_pin_set list`;`after:source_full_env`;`CIThm cv`]SOURCE_ANYFUEL_INITIAL_NO_FALSE) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN
  ASM_MESON_TAC[SOURCE_FULL_THEOREM_INSTALLED]);;

let SOURCE_ANYFUEL_INITIAL_FALSE_DECL_FROM_CORE = prove
 (`!C mode pins ds cv value out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_fueledRun mode pins ds source_fullEmpty out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_ANYFUEL_INITIAL_FALSE_DECL]);;

let SOURCE_ACTUAL_CACHED_DECLS_MODEL_FROM_CORE = prove
 (`!C fuel mode exclusive key pins ds out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_actualCachedCheckDecls fuel mode exclusive key pins ds=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED;SOURCE_ANYFUEL_INITIAL_MODEL_FROM_CORE]);;

let SOURCE_ACTUAL_CACHED_BYTES_MODEL_FROM_CORE = prove
 (`!C fuel mode exclusive key pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_BYTES_FUELED;SOURCE_ANYFUEL_INITIAL_MODEL_FROM_CORE]);;

let SOURCE_ACTUAL_CACHED_DECLS_MODEL_DIRECT_FROM_CORE = prove
 (`!C fuel mode exclusive key pins ds out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_actualCachedCheckDecls fuel mode exclusive key pins ds=INR out ==>
   Model(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_DECLS_MODEL_FROM_CORE;MODEL_OF_ENVMODEL]);;

let SOURCE_ACTUAL_CACHED_BYTES_MODEL_DIRECT_FROM_CORE = prove
 (`!C fuel mode exclusive key pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   Model(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_BYTES_MODEL_FROM_CORE;MODEL_OF_ENVMODEL]);;

let SOURCE_ACTUAL_CACHED_BYTES_KNOT_FROM_CORE = prove
 (`!C fuel mode exclusive key pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   ?cval. !phi f checks. source_verifiedChecks checks ==>
    source_callsSound(ST_ops C)cval(source_flattenEnv out)phi(source_pureKnot checks f)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_BYTES_FUELED;SOURCE_ANYFUEL_INITIAL_KNOT_FROM_CORE]);;

let SOURCE_ACTUAL_CACHED_BYTES_NO_FALSE_OUT = prove
 (`!C fuel mode exclusive key pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   full_chunksHaveFalseRecords chunks ==>
   ~(source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:bool`;`key:num`;
    `pins:nat_pin_set list`;`chunks:(num list)list`;`out:source_full_env`]
    SOURCE_ACTUAL_CACHED_BYTES_FALSE_RECORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pre:kdeclaration list`
    (X_CHOOSE_THEN `st:state_d`
      (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `v:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`C:V set_core`;`mode:source_mode`;`pins:nat_pin_set list`;
    `source_prepare pre(st_decls st)`;`MK_constant_val n[](EConst falseName[])`;
    `v:kexpr`;`out:source_full_env`]SOURCE_ANYFUEL_INITIAL_FALSE_DECL_FROM_CORE) THEN
  ASM_REWRITE_TAC[cv_type]);;

let SOURCE_ACTUAL_CACHED_BYTES_REJECTS_FALSE_FROM_CORE = prove
 (`!C fuel mode exclusive key pins chunks.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   full_chunksHaveFalseRecords chunks ==>
   ?err. source_actualCachedRunBytes fuel mode exclusive key pins chunks=INL err`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `source_actualCachedRunBytes fuel mode exclusive key pins chunks`(cases "sum")) THENL
   [EXISTS_TAC `a:source_split_byte_failure` THEN REFL_TAC;
    ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BYTES_NO_FALSE_OUT]]);;

let source_actual_cached_sound_theorems = [
  "SOURCE_FUELED_RUN_MEMBER_STEP", SOURCE_FUELED_RUN_MEMBER_STEP;
  "SOURCE_ANYFUEL_INITIAL_FALSE_DECL", SOURCE_ANYFUEL_INITIAL_FALSE_DECL;
  "SOURCE_ANYFUEL_INITIAL_FALSE_DECL_FROM_CORE", SOURCE_ANYFUEL_INITIAL_FALSE_DECL_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_DECLS_MODEL_FROM_CORE", SOURCE_ACTUAL_CACHED_DECLS_MODEL_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_BYTES_MODEL_FROM_CORE", SOURCE_ACTUAL_CACHED_BYTES_MODEL_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_DECLS_MODEL_DIRECT_FROM_CORE", SOURCE_ACTUAL_CACHED_DECLS_MODEL_DIRECT_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_BYTES_MODEL_DIRECT_FROM_CORE", SOURCE_ACTUAL_CACHED_BYTES_MODEL_DIRECT_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_BYTES_KNOT_FROM_CORE", SOURCE_ACTUAL_CACHED_BYTES_KNOT_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_BYTES_NO_FALSE_OUT", SOURCE_ACTUAL_CACHED_BYTES_NO_FALSE_OUT;
  "SOURCE_ACTUAL_CACHED_BYTES_REJECTS_FALSE_FROM_CORE", SOURCE_ACTUAL_CACHED_BYTES_REJECTS_FALSE_FROM_CORE];;

let () =
  assert (List.length (axioms()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed theorem " ^ name);
    Printf.printf "[SOURCE ACTUAL CACHED SOUND VERIFIED] %s\n%!" name)
    source_actual_cached_sound_theorems;;
