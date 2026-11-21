(* Exact generated IH parts and positive stored index packing identify
   the motive bound of the actual recursive call row. *)
open Con_leche;;
open Source_positive_call_bound;;
let SOURCE_STORED_CALL_ROW_POSITIVE_BOUND = prove
 (`!S data levels member g rd x fvs ws row vs indices cval env phi rho prefix fields args D m lev s.
   let t=FST(SND row) in
   let tag=source_callRecursor rd t in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let target=source_callValuation rho prefix fields args in
   let iv=MAP(\a. interp S cval env(source_readAt(d+LENGTH(vs:kexpr list))a)phi target)indices in
   let v=interp S cval env(source_readAt(d+LENGTH(vs:kexpr list))(mkAppN(source_getDefault fvs(FST(row:num#num#num))(EBVar 0))vs))phi target in
   SetTheory S /\ MEM t(source_readClasses rd) /\
   source_ihParts g t(SND(SND row))(source_getDefault ws(FST(row:num#num#num))(EBVar 0))d=SOME(vs,indices) /\
   data tag=D /\ levels tag=lev /\ member tag=m /\
   ~(source_lfpIndexLevel D lev m=0) /\ LENGTH(indices:kexpr list)=LENGTH(source_lfpIndices D m) /\
   source_prefixBinders g=SOME(source_genPrefix g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_fvarRange(source_motVar g t)<=LENGTH(source_genPrefix g) /\
   source_bvarBound(source_motVar g t)=0 /\ LENGTH fields=source_ctorNumFields x ==>
   source_generatedBound S data member g rd prefix
    (source_callTarget S cval env phi(source_classPoint S data levels member)rho
     (source_callRow g rd x fvs ws row)prefix fields args)=
   spine_apps S(interp S cval env(source_readAt d(source_motVar g t))phi(source_consValues(APPEND prefix fields)rho))
     (APPEND iv[v])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rd:source_class_read`;`FST(SND(row:num#num#num))`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callRow g rd x fvs ws row=
    (source_callRecursor rd(FST(SND row)),
     source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs),
     MAP(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list)))indices,
     source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))
      (mkAppN(source_getDefault fvs(FST(row:num#num#num))(EBVar 0))vs))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_ROW_PARTS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`member:num->num`;
    `g:source_class_gen`;`rd:source_class_read`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`fields:V list`;`args:V list`;`source_callRow g rd x fvs ws row`;
    `MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))a)phi
       (source_callValuation rho prefix fields args))indices`;
    `interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))
      (mkAppN(source_getDefault fvs(FST(row:num#num#num))(EBVar 0))vs))phi(source_callValuation rho prefix fields args)`;
    `s:num`]SOURCE_GENERATED_CALL_POSITIVE_BOUND) THEN
  ASM_REWRITE_TAC[FST;SND;GSYM MAP_o;o_DEF;LENGTH_MAP] THEN
  REWRITE_TAC[ADD_ASSOC] THEN ASM_REWRITE_TAC[]);;
let source_positive_stored_call_bound_theorems=[
 "SOURCE_STORED_CALL_ROW_POSITIVE_BOUND",SOURCE_STORED_CALL_ROW_POSITIVE_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE STORED CALL BOUND VERIFIED] %s\n%!" name)source_positive_stored_call_bound_theorems;;
