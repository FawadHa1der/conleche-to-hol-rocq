(* Exact class-major lookup and outside-class inference pins from RecCheck. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_quick;;
open Source_canon;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_records;;
let SOURCE_TARGET_CTORS_OF = new_definition
 `source_targetCtorsOf env i=source_nestContainer(SourceNestCtx [] [] 0 [] [] LZero(Env_find env))i`;;
let SOURCE_TARGET_OUTSIDE_INST = new_definition
 `source_targetOutsideInst env i us ds=match Env_find env i with SOME(CIIndAll cv caps) ->
   source_bind(source_unwrap SourceInvalid SourceContainerParameters
    (source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))))(\ty.
     match source_piBinders ty with bs,ESort s -> INR(LENGTH bs,s) | _ -> source_fail SourceInvalid SourceContainerSort)
   | _ -> source_fail SourceInvalid SourceMissingContainer`;;
let SOURCE_TARGET_MAJOR_OF = new_definition
 `source_targetMajorOf env p ctors pfvs fvs mty=let args=getAppArgs mty in
  match getAppFn mty with EConst i us ->
   (match source_findIndex i(source_memberNames p) with
    SOME t -> source_bind(source_unwrap SourceInternal SourceMissingHole(source_nthOption(source_bs_members p)t))(\ms.
     source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_nthOption ctors t))(\cs.
     source_bind(source_guard(us=MAP LParam(source_blockLps p) /\ source_take(source_bs_nP p)args=source_take(source_bs_nP p)fvs)
       SourceInvalid SourceParameterMismatch)(\unused.
      INR(SourceTargetMajor i us(source_take(source_bs_nP p)fvs)(source_bs_nP p)(source_ms_nIdx ms)cs(SOME t)[]pfvs))))
    | NONE -> source_bind(source_guard(~(i=quotName))SourceInvalid SourceNonValidOccurrence)(\unused.
      source_bind(source_unwrap SourceInvalid SourceMissingContainer(source_targetCtorsOf env i))(\q.
      let ds=source_take(FST q)args in
      source_bind(source_guard(LENGTH ds=FST q /\ ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_bs_nP p)ds)
       SourceInvalid SourceContainerLocalVariable)(\unused.
      source_bind(source_guard(EX(source_nestOcc(source_memberNames p)0 0)ds)SourceInvalid SourceNonValidOccurrence)(\unused.
      source_bind(source_targetOutsideInst env i us ds)(\ni.
      source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv(SND ni)(source_bs_resSort p)))(\ok.
      source_bind(source_guard ok SourceInvalid SourceUniverseMismatch)(\unused.
       INR(SourceTargetMajor i us ds(FST q)(FST ni)(SND q)NONE [] pfvs)))))))))
   | _ -> source_fail SourceInvalid SourceMissingContainer`;;
let SOURCE_TARGET_PIN_TYS = new_recursive_definition list_RECURSION
 `(!r env d. source_targetPinTys r env d []=INR T) /\
  (!x xs r env d. source_targetPinTys r env d(CONS x xs)=
   source_bind(source_call_infer r env d x)(\unused. source_targetPinTys r env d xs))`;;
let SOURCE_TARGET_MAJOR_PINS = new_definition
 `source_targetMajorPins r env rp m=match source_majorMember m with SOME t -> INR T | NONE ->
   source_bind(source_targetPinTys r env rp(source_majorArgs m))(\unused.
   source_bind(source_call_infer r env rp(mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m)))(\unused. INR T))`;;
let SOURCE_TARGET_CTOR_AT = new_definition
 `source_targetCtorAt m c=match source_majorMember m with SOME t -> cv_type c
   | NONE -> source_instantiateLevels(cv_lparams c)(source_majorLevels m)(cv_type c)`;;
let SOURCE_TARGET_PIN_TYS_RUN = prove
 (`!xs r env d. source_targetPinTys r env d xs=INR T <=> ALL(\x. ?ty. source_call_infer r env d x=INR ty)xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_TARGET_PIN_TYS;SOURCE_BIND_SUCCESS;ALL] THEN MESON_TAC[]);;
let SOURCE_TARGET_PIN_TYS_UNIT = prove
 (`!xs r env d out. source_targetPinTys r env d xs=INR out ==> out=T`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_PIN_TYS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_TARGET_MAJOR_OUTSIDE_PINS = prove
 (`!r env rp m. source_majorMember m=NONE ==>
   (source_targetMajorPins r env rp m=INR T <=>
    ALL(\x. ?ty. source_call_infer r env rp x=INR ty)(source_majorArgs m) /\
    ?ty. source_call_infer r env rp(mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m))=INR ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  MESON_TAC[SOURCE_TARGET_PIN_TYS_RUN;SOURCE_TARGET_PIN_TYS_UNIT]);;
let SOURCE_TARGET_MAJOR_MEMBER_RUN = prove
 (`!env p ctors pfvs fvs mty i us t m.
   getAppFn mty=EConst i us /\ source_findIndex i(source_memberNames p)=SOME t ==>
   (source_targetMajorOf env p ctors pfvs fvs mty=INR m <=>
    ?ms cs. source_nthOption(source_bs_members p)t=SOME ms /\ source_nthOption ctors t=SOME cs /\
     us=MAP LParam(source_blockLps p) /\ source_take(source_bs_nP p)(getAppArgs mty)=source_take(source_bs_nP p)fvs /\
     m=SourceTargetMajor i us(source_take(source_bs_nP p)fvs)(source_bs_nP p)(source_ms_nIdx ms)cs(SOME t)[]pfvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let source_target_major_theorems = [
 "SOURCE_TARGET_PIN_TYS_RUN",SOURCE_TARGET_PIN_TYS_RUN;
 "SOURCE_TARGET_PIN_TYS_UNIT",SOURCE_TARGET_PIN_TYS_UNIT;
 "SOURCE_TARGET_MAJOR_OUTSIDE_PINS",SOURCE_TARGET_MAJOR_OUTSIDE_PINS;
 "SOURCE_TARGET_MAJOR_MEMBER_RUN",SOURCE_TARGET_MAJOR_MEMBER_RUN];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TARGET MAJOR VERIFIED] %s\n%!" name)source_target_major_theorems;;
