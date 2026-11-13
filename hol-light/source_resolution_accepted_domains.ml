(* Accepted temporary formers, the actual recursive checker and exact root
   normalization supply prior support of the recorded nonrecursive fields.
   Literal dependencies remain an explicit raw-signature obligation. *)
open Con_leche;;
open Source_resolution_read_domains;;
let SOURCE_ACCEPTED_NONREC_RECORD_RESOLVES = prove
 (`!S cval env r p isRec out cvs p1 mode depth ctx hs ms cv nf cs st ks closed outs st'.
   source_storedResolved env env /\ source_resolutionProjections env env /\ source_resolutionInstalledHeads env env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ ~source_blockRawRec p1 /\
   MEM ms(source_bs_members p1) /\ MEM(cv,nf)(source_ms_ctors ms) /\
   source_checkConstantVal(source_pureKnot mode depth)out cv=INR T /\
   ALL(source_literalsResolved env)(FST(source_piBinders(cv_type cv))) /\
   source_nestCtors ctx(source_pureKnot mode depth)out
     (\crest. source_nestPos(source_pureKnot mode depth)out ctx(source_whnfWalkFuel crest))[]
     (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
      INR(CONS(ks,closed)outs,st') ==>
   ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)nf closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolutionCalls env out(source_pureKnot mode depth)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT];ALL_TAC] THEN
  SUBGOAL_THEN `source_piDomainsResolved env(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_NONREC_DOMAINS_RESOLVED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)hs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NONREC_CTOR_FIELDS_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`source_pureKnot mode depth`;`out:kenv`;`source_whnfWalkFuel`;
    `[]:source_nest_hole list`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`hs:kexpr list`;
    `cv:constant_val`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NONREC_CTOR_DOMAINS]);;
let SOURCE_ACCEPTED_RECORD_FIELDS_REFLECT = prove
 (`!S cval env r p isRec out cvs p1 ctx iws fields results phi rho hi us ds names holes c q.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   ALL(source_constsResolve env)(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))) /\
   source_ctorRecordSemantic S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho hi us ds names holes c q ==>
   source_goodFields S cval env phi rho(source_readCtorFields hi(SND c)(SND q)) /\
   (!xs. source_spineFit S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho
      (source_readCtorFields hi(SND c)(SND q))xs <=> source_spineFit S cval env phi rho(source_readCtorFields hi(SND c)(SND q))xs) /\
   (!w. source_fieldTower S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho w
      (source_readCtorFields hi(SND c)(SND q))=source_fieldTower S cval env phi rho w(source_readCtorFields hi(SND c)(SND q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\ env_tables out=env_tables env`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho
    (source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_SEMANTIC_FIELDS];ALL_TAC] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_GOOD_FIELDS];ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT];ASM_MESON_TAC[SOURCE_RESOLVED_FIELD_TOWER]]);;
let source_resolution_accepted_domains_theorems=[
 "SOURCE_ACCEPTED_NONREC_RECORD_RESOLVES",SOURCE_ACCEPTED_NONREC_RECORD_RESOLVES;
 "SOURCE_ACCEPTED_RECORD_FIELDS_REFLECT",SOURCE_ACCEPTED_RECORD_FIELDS_REFLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ACCEPTED DOMAINS VERIFIED] %s\n%!" name)source_resolution_accepted_domains_theorems;;
