(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_literal_prior;;
open Source_anyfuel_prefix;;
open Source_declaration_checks;;
open Source_literal_opening;;
open Source_resolution_pullback;;
open Source_return_value_support;;

let SOURCE_ANYFUEL_ACCEPTED_RETURN_VALUE_SUPPORT = prove
 (`!mode anyFuel r env p isRec out cvs p1 cv names us ds holes crest nf hi vars body lo d.
   source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) /\ source_nestResHead body /\ source_returnNames out 0 body /\
   ALL(\a. ~source_nestOcc(source_memberNames p1)lo hi a)(getAppArgs body) ==>
   ALL(source_valueResolved env)(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RETURN_VALUE_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_memberNames p1`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_OPENED_LITERALS_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`;`cv:constant_val`;`names:kname list`;`us:klevel list`;
      `ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`nf:num`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_OUTSIDE]]);;

let SOURCE_ANYFUEL_CHECKED_OPENED_LITERALS_PRIOR = prove
 (`!mode anyFuel r env p isRec out cvs p1 cv names us ds holes crest nf hi vars body.
   source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) ==>
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_OPEN THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`crest:kexpr`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_TERM_LITERALS_CREST THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN ASM_REWRITE_TAC[SOURCE_TERM_LITERALS_LEVELS] THEN
  MATCH_MP_TAC SOURCE_LITERALS_TERM THEN MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_FORMER_LITERAL_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_return_value_support_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_RETURN_VALUE_SUPPORT",SOURCE_ANYFUEL_ACCEPTED_RETURN_VALUE_SUPPORT;
 "SOURCE_ANYFUEL_CHECKED_OPENED_LITERALS_PRIOR",SOURCE_ANYFUEL_CHECKED_OPENED_LITERALS_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_return_value_support_theorems;;
