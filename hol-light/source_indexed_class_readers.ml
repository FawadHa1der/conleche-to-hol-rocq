(* Exact FEnv.find? readers for outside inductive classes. The archived
   Env-based readers are retained for canonical serial refinement only;
   frozen workers must consult their base index as well as local pushes. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_indexed_lookup_v2;;
open Source_target_major;;
open Source_class_targets;;
open Source_nest_context;;
open Source_table_records;;
open Source_table_flatten;;
open Source_inference;;
let SOURCE_INDEXED_TARGET_CTORS_OF = new_definition
 `source_indexedTargetCtorsOf fe i=source_nestContainer(SourceNestCtx [] [] 0 [] [] LZero(source_indexedFind fe))i`;;
let SOURCE_INDEXED_TARGET_OUTSIDE_INST = new_definition
 `source_indexedTargetOutsideInst fe i us ds=match source_indexedFind fe i with SOME(CIIndAll cv caps) ->
   source_bind(source_unwrap SourceInvalid SourceContainerParameters
    (source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))))(\ty.
     match source_piBinders ty with bs,ESort s -> INR(LENGTH bs,s) | _ -> source_fail SourceInvalid SourceContainerSort)
   | _ -> source_fail SourceInvalid SourceMissingContainer`;;
let SOURCE_INDEXED_TARGET_MAJOR_OF = new_definition
 `source_indexedTargetMajorOf fe p ctors pfvs fvs mty=let args=getAppArgs mty in
  match getAppFn mty with EConst i us ->
   (match source_findIndex i(source_memberNames p) with
    SOME t -> source_bind(source_unwrap SourceInternal SourceMissingHole(source_nthOption(source_bs_members p)t))(\ms.
     source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_nthOption ctors t))(\cs.
     source_bind(source_guard(us=MAP LParam(source_blockLps p) /\ source_take(source_bs_nP p)args=source_take(source_bs_nP p)fvs)
       SourceInvalid SourceParameterMismatch)(\unused.
      INR(SourceTargetMajor i us(source_take(source_bs_nP p)fvs)(source_bs_nP p)(source_ms_nIdx ms)cs(SOME t)[]pfvs))))
    | NONE -> source_bind(source_guard(~(i=quotName))SourceInvalid SourceNonValidOccurrence)(\unused.
      source_bind(source_unwrap SourceInvalid SourceMissingContainer(source_indexedTargetCtorsOf fe i))(\q.
      let ds=source_take(FST q)args in
      source_bind(source_guard(LENGTH ds=FST q /\ ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_bs_nP p)ds)
       SourceInvalid SourceContainerLocalVariable)(\unused.
      source_bind(source_guard(EX(source_nestOcc(source_memberNames p)0 0)ds)SourceInvalid SourceNonValidOccurrence)(\unused.
      source_bind(source_indexedTargetOutsideInst fe i us ds)(\ni.
      source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv(SND ni)(source_bs_resSort p)))(\ok.
      source_bind(source_guard ok SourceInvalid SourceUniverseMismatch)(\unused.
       INR(SourceTargetMajor i us ds(FST q)(FST ni)(SND q)NONE [] pfvs)))))))))
   | _ -> source_fail SourceInvalid SourceMissingContainer`;;
let SOURCE_INDEXED_CLASS_NPC_OF = new_definition
 `source_indexedClassNPcOf p fe i=if MEM i(source_memberNames p) then source_bs_nP p
   else match source_indexedFind fe i with SOME(CIIndAll cv caps) -> caps_nparams caps | _ -> 0`;;
let SOURCE_INDEXED_CLASS_READERS_REFINEMENT = prove
 (`!fe env.(!n.source_indexedFind fe n=Env_find env n) ==>
   (!i.source_indexedTargetCtorsOf fe i=source_targetCtorsOf env i) /\
   (!i us ds.source_indexedTargetOutsideInst fe i us ds=source_targetOutsideInst env i us ds) /\
   (!p ctors pfvs fvs mty.source_indexedTargetMajorOf fe p ctors pfvs fvs mty=
     source_targetMajorOf env p ctors pfvs fvs mty) /\
   (!p i.source_indexedClassNPcOf p fe i=source_classNPcOf p env i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ETA_AX] o REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_TARGET_CTORS_OF;SOURCE_TARGET_CTORS_OF;
    SOURCE_INDEXED_TARGET_OUTSIDE_INST;SOURCE_TARGET_OUTSIDE_INST;
    SOURCE_INDEXED_TARGET_MAJOR_OF;SOURCE_TARGET_MAJOR_OF;
    SOURCE_INDEXED_CLASS_NPC_OF;SOURCE_CLASS_NPC_OF]);;
let SOURCE_INDEXED_CLASS_READERS_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!i.source_indexedTargetCtorsOf left i=source_indexedTargetCtorsOf right i) /\
   (!i us ds.source_indexedTargetOutsideInst left i us ds=source_indexedTargetOutsideInst right i us ds) /\
   (!p ctors pfvs fvs mty.source_indexedTargetMajorOf left p ctors pfvs fvs mty=
     source_indexedTargetMajorOf right p ctors pfvs fvs mty) /\
   (!p i.source_indexedClassNPcOf p left i=source_indexedClassNPcOf p right i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ETA_AX] o REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_TARGET_CTORS_OF;SOURCE_INDEXED_TARGET_OUTSIDE_INST;
    SOURCE_INDEXED_TARGET_MAJOR_OF;SOURCE_INDEXED_CLASS_NPC_OF]);;
let SOURCE_INDEXED_CLASS_READERS_CANONICAL = prove
 (`!before.
   (!i.source_indexedTargetCtorsOf(source_indexedMake before)i=
     source_targetCtorsOf(source_flattenEnv before)i) /\
   (!i us ds.source_indexedTargetOutsideInst(source_indexedMake before)i us ds=
     source_targetOutsideInst(source_flattenEnv before)i us ds) /\
   (!p ctors pfvs fvs mty.source_indexedTargetMajorOf(source_indexedMake before)p ctors pfvs fvs mty=
     source_targetMajorOf(source_flattenEnv before)p ctors pfvs fvs mty) /\
   (!p i.source_indexedClassNPcOf p(source_indexedMake before)i=
     source_classNPcOf p(source_flattenEnv before)i)`,
  GEN_TAC THEN MATCH_MP_TAC SOURCE_INDEXED_CLASS_READERS_REFINEMENT THEN
  REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND]);;
let SOURCE_INDEXED_FROZEN_CLASS_READER_COUNTEREXAMPLE = prove
 (`!p i. ~MEM i(source_memberNames p) ==>
   let ci=CIIndAll(MK_constant_val i [](ESort LZero))
     (MK_ind_caps F NAnon 0 0 F 0 F(SOME [])[] 1[]) in
   let worker=source_indexedWorkerView(\n.if n=i then SOME(0,0,0)else NONE)[([ci],[])]1 in
   source_indexedClassNPcOf p worker i=1 /\
   source_classNPcOf p(source_flattenEnv(source_indexedEnv worker))i=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_INDEXED_CLASS_NPC_OF;SOURCE_CLASS_NPC_OF;
    SOURCE_INDEXED_WORKER_VIEW;SOURCE_INDEXED_FIND;SOURCE_INDEXED_MAP;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_BASE;SOURCE_FROZEN_BASE_FIND;SOURCE_INDEXED_ENV;SOURCE_FULL_EMPTY;
    SOURCE_FLATTEN_ENV;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;ENV_FIND;env_consts;
    find_const;LENGTH;EL;HD;TL;FST;SND;caps_nparams;ONE;LT_0] THEN CONV_TAC NUM_REDUCE_CONV);;
let source_indexed_class_readers_theorems=[
 "SOURCE_INDEXED_CLASS_READERS_REFINEMENT",SOURCE_INDEXED_CLASS_READERS_REFINEMENT;
 "SOURCE_INDEXED_CLASS_READERS_CONGRUENCE",SOURCE_INDEXED_CLASS_READERS_CONGRUENCE;
 "SOURCE_INDEXED_CLASS_READERS_CANONICAL",SOURCE_INDEXED_CLASS_READERS_CANONICAL;
 "SOURCE_INDEXED_FROZEN_CLASS_READER_COUNTEREXAMPLE",SOURCE_INDEXED_FROZEN_CLASS_READER_COUNTEREXAMPLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED CLASS READERS VERIFIED] %s\n%!" name)source_indexed_class_readers_theorems;;

