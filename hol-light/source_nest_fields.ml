(* The actual positivity field and constructor loops, parameterized by the
   recursive walk used by nestPos. Normal forms are outputs, not replacements
   for the declared constructors installed in the environment. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
let SOURCE_NEST_RES_HEAD = new_definition
 `source_nestResHead e <=> match getAppFn e with EFVar i ty -> T | _ -> F`;;
let SOURCE_NEST_FIELDS = new_recursive_definition num_RECURSION
 `(!rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state)).
   !prog base j cur st. source_nestFields rec prog base 0 j cur st=INR([],([],(cur,st)))) /\
  (!n rec prog base j cur st. source_nestFields rec prog base(SUC n)j cur st=match cur with
   EForall a b -> source_bind(rec prog(base+j)0 a st)(\q.
     source_bind(source_nestFields rec prog base n(SUC j)(source_inst1(EFVar(base+j)a)0 b)(SND(SND q)))(\qs.
       INR(CONS(FST q)(FST qs),(CONS(FST(SND q))(FST(SND qs)),SND(SND qs)))))
   | _ -> source_fail SourceInvalid SourceCtorTelescope)`;;
let SOURCE_NEST_CTOR_NF = new_definition
 `source_nestCtorNf ctx prog hi us ds cv nds cur=
  SourceNestCtorNf(cv_name cv)us(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)
   (source_replaceFVars(source_nestHoleImg ctx prog)(source_closeTelescope nds hi cur))`;;
let SOURCE_NEST_CTORS = new_recursive_definition list_RECURSION
 `(!ctx r env rec prog hi us ds names holes st. source_nestCtors ctx r env rec prog hi us ds names holes [] st=INR([],st)) /\
  (!c cs ctx r env rec prog hi us ds names holes st. source_nestCtors ctx r env rec prog hi us ds names holes(CONS c cs)st=
   source_bind(source_guard(source_nameNodup(cv_lparams(FST c)))SourceInvalid SourceDuplicateLevels)(\unused.
   source_bind(source_unwrap SourceInvalid SourceContainerParameters(source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))))(\crest.
   source_bind(source_call_infer r env hi crest)(\ty.
   source_bind(source_ensureSort r env hi ty)(\u.
   source_bind(source_nestFields(rec crest)prog hi(SND c)0 crest st)(\q.
   let ks=FST q in let nds=FST(SND q) in let cur=FST(SND(SND q)) in let st0=SND(SND(SND q)) in
   source_bind(source_guard(~EX(\i. ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) /\
      source_structUsedLater(source_closeTelescope nds hi cur)0 i)(list_of_seq(\i. i)(SND c)))SourceInvalid SourceDependentRecursiveField)(\unused.
   source_bind(source_guard(source_nestResHead cur /\ ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs cur))SourceInvalid SourceCtorReturn)(\unused.
   let st1=SourceNestState(source_stateKeys st0)(source_stateActive st0)
     (APPEND(source_stateCtorNfs st0)[source_nestCtorNf ctx prog hi us ds(FST c)nds cur]) in
   source_bind(source_nestCtors ctx r env rec prog hi us ds names holes cs st1)(\qs.
     INR(CONS(ks,source_closeTelescope nds hi cur)(FST qs),SND qs))))))))))`;;
let SOURCE_NEST_GROUP_CTORS = new_recursive_definition list_RECURSION
 `(!ctx np. source_nestGroupCtors ctx np []=INR []) /\
  (!c cs ctx np. source_nestGroupCtors ctx np(CONS c cs)=
   source_bind(source_unwrap SourceInvalid SourceNonValidOccurrence(source_nestContainer ctx c))(\q.
   source_bind(source_guard(FST q=np \/ LENGTH(SND q)=0)SourceInvalid SourceContainerParameters)(\unused.
   source_bind(source_nestGroupCtors ctx np cs)(\rest. INR(APPEND(SND q)rest)))))`;;
let SOURCE_NEST_FIELDS_LENGTH = prove
 (`!n rec prog base j cur st ks nds body st'.
   source_nestFields rec prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   LENGTH ks=n /\ LENGTH nds=n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS] THEN
    STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `LENGTH(FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))=n /\ LENGTH(FST(SND qs))=n` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR]; ASM_MESON_TAC[LENGTH]]]);;
let SOURCE_NEST_CTORS_HEAD_TYPED = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st out.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR out ==>
   source_nameNodup(cv_lparams cv) /\
   ?crest ty u. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
     source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u`,
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;FST;SND;LET_DEF;LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_CTORS_LENGTH = prove
 (`!cs ctx r env rec prog hi us ds names holes st outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR(outs,st') ==> LENGTH outs=LENGTH cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(FST(x''''''':(source_nest_kind list#kexpr)list#source_nest_state))=LENGTH(t:(constant_val#num)list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR]; ASM_MESON_TAC[LENGTH]]]);;
let source_nest_fields_theorems = [
 "SOURCE_NEST_FIELDS_LENGTH",SOURCE_NEST_FIELDS_LENGTH;
 "SOURCE_NEST_CTORS_HEAD_TYPED",SOURCE_NEST_CTORS_HEAD_TYPED;
 "SOURCE_NEST_CTORS_LENGTH",SOURCE_NEST_CTORS_LENGTH];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST FIELDS VERIFIED] %s\n%!" name)source_nest_fields_theorems;;
