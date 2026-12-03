(* The exact recorded field checked by K.53 is the restored field from
   its own positivity derivation. Both telescope lengths are recovered
   from the executed classifier and that particular derivation. *)
open Con_leche;;
open Source_class_fields;;
open Source_positivity_telescope_shape;;
open Source_generated_normalized_domains;;
open Source_nest_fields;;
open Source_nest_records;;
let SOURCE_POS_CLASSIFIED_FIELD_ERASURE = prove
 (`!r normalEnv env ctx prog hi nf crest ks nds body ts p tys rd classes c cv out us ds fvs tail es i nd field.
   source_posDeriv r normalEnv ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
   source_classCtorOf r env p tys rd classes c(cv,nf)=INR out /\
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH(nds:kexpr list))body /\
   (!j h. source_nestHoleImg ctx prog j=SOME h ==> source_bvarBound h=0) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorWalked out)(source_bs_nP p+source_blockK p)=SOME(fvs,tail) /\
   source_targetPiDomsWith fvs(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es /\
   source_nthOption nds i=SOME nd /\ source_nthOption es i=SOME field ==>
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
    (source_fieldOpenImages(source_nestHoleImg ctx prog)hi(source_bs_nP p+source_blockK p))nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `hi:num`;`nf:num`;`0`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
     `ts:source_pos_tree list`]SOURCE_POS_TELE_SHAPE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctorNumFields out=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
     `classes:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]
     SOURCE_CLASS_CTOR_FIELDS) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[SND]];ALL_TAC] THEN
  MP_TAC(SPECL[`nds:kexpr list`;`source_nestHoleImg ctx prog`;`hi:num`;`source_bs_nP p+source_blockK p`;
    `body:kexpr`;`source_ctorWalked out`;`fvs:kexpr list`;`tail:kexpr`;`es:kexpr list`;`i:num`;`nd:kexpr`;`field:kexpr`]
    SOURCE_GENERATED_NORMALIZED_FIELD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[ASSUME `LENGTH(nds:kexpr list)=nf`;GSYM(ASSUME `source_ctorNumFields out=nf`)] THEN FIRST_ASSUM ACCEPT_TAC;
      ACCEPT_TAC(REWRITE_RULE[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE]
       (ASSUME `source_targetPiDomsWith fvs(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es`))];
    DISCH_THEN ACCEPT_TAC]);;
let source_positivity_classified_field_erasure_theorems=[
 "SOURCE_POS_CLASSIFIED_FIELD_ERASURE",SOURCE_POS_CLASSIFIED_FIELD_ERASURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CLASSIFIED FIELD ERASURE VERIFIED] %s\n%!" name)source_positivity_classified_field_erasure_theorems;;
