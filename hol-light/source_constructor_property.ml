(* Execution provenance survives the complete actual constructor list.
   Recursive field callbacks will be discharged by fueled induction. *)
open Con_leche;;
open Source_record_property;;
let SOURCE_NEST_CTORS_PROPERTY = prove
 (`!cs P ctx r env fuel prog hi us ds names holes st out.
   source_ctorRecordRule P ctx r env prog hi us ds names holes cs /\
   source_nfAll P st /\
   (!crest dep e before q. source_nfAll P before /\
     source_nestPos r env ctx(fuel crest)prog dep 0 e before=INR q ==>
     source_nfAll P(SND(SND q))) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR out ==>
   source_nfAll P(SND out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
    `out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_EXECUTION_STEP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
    (X_CHOOSE_THEN `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
     (X_CHOOSE_THEN `rest:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC)))))) THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
     (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
       [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `source_nfAll P next` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_NF_ALL_RECORD THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SND(h:constant_val#num)`;`source_nestPos r env ctx((fuel:kexpr->num)crest)`;
       `P:source_nest_ctor_nf->bool`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;
       `st:source_nest_state`;`FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
       `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
       `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
       `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]
       SOURCE_NEST_FIELDS_PROPERTY) THEN ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `source_ctorRecordRule P ctx r env prog hi us ds names holes(CONS(h:constant_val#num)t)` THEN
      REWRITE_TAC[SOURCE_CTOR_RECORD_RULE] THEN
      DISCH_THEN(MP_TAC o SPECL[`FST(h:constant_val#num)`;`SND(h:constant_val#num)`;
       `(fuel:kexpr->num)crest`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;`st:source_nest_state`;
       `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
       `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
       `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
       `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
      ASM_REWRITE_TAC[MEM;PAIR]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`P:source_nest_ctor_nf->bool`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ASM_REWRITE_TAC[SND] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RECORD_RULE_TAIL THEN EXISTS_TAC `h:constant_val#num` THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;
let source_constructor_property_theorems=["SOURCE_NEST_CTORS_PROPERTY",SOURCE_NEST_CTORS_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONSTRUCTOR PROPERTY VERIFIED] %s\n%!" name)source_constructor_property_theorems;;
