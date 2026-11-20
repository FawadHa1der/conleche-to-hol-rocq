(* A retained normalized constructor record carries an actual executed
   crest, inference/sort check and fueled field walk. This predicate is
   established by traversal preservation, not accepted as a semantic oracle. *)
open Con_leche;;
open Source_normal_record_state;;
open Source_nest_walk;;
let SOURCE_NF_EXECUTION = new_definition
 `source_nfExecution r env ctx entry <=>
   ?fuel prog hi us ds names holes cv nf crest ty u st ks nds body st'.
    entry=source_nestCtorNf ctx prog hi us ds cv nds body /\
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st')))`;;
let SOURCE_NFS_EXECUTED = new_definition
 `source_nfsExecuted r env ctx st <=> ALL(source_nfExecution r env ctx)(source_stateCtorNfs st)`;;
let SOURCE_NFS_EXECUTED_EMPTY = prove
 (`!r env ctx. source_nfsExecuted r env ctx source_emptyNestState`,
  REWRITE_TAC[SOURCE_NFS_EXECUTED;SOURCE_NEST_EMPTY_STATE;SOURCE_STATECTORNFS;ALL]);;
let SOURCE_NFS_EXECUTED_REKEY = prove
 (`!r env ctx st keys active. source_nfsExecuted r env ctx st ==>
   source_nfsExecuted r env ctx(SourceNestState keys active(source_stateCtorNfs st))`,
  REWRITE_TAC[SOURCE_NFS_EXECUTED;SOURCE_STATECTORNFS]);;
let SOURCE_NFS_EXECUTED_RECORD = prove
 (`!r env ctx st entry. source_nfsExecuted r env ctx st /\ source_nfExecution r env ctx entry ==>
   source_nfsExecuted r env ctx(SourceNestState(source_stateKeys st)(source_stateActive st)(APPEND(source_stateCtorNfs st)[entry]))`,
  REWRITE_TAC[SOURCE_NFS_EXECUTED;SOURCE_STATECTORNFS;ALL_APPEND;ALL]);;
let SOURCE_NEST_CTORS_EXECUTION_STEP = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st out.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR out ==>
   source_nameNodup(cv_lparams cv) /\
   ?crest ty u q rest.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(rec crest)prog hi nf 0 crest st=INR q /\
    source_nestCtors ctx r env rec prog hi us ds names holes cs
      (SourceNestState(source_stateKeys(SND(SND(SND q))))(source_stateActive(SND(SND(SND q))))
       (APPEND(source_stateCtorNfs(SND(SND(SND q))))
        [source_nestCtorNf ctx prog hi us ds cv(FST(SND q))(FST(SND(SND q)))]))=INR rest /\
    out=(CONS(FST q,source_closeTelescope(FST(SND q))hi(FST(SND(SND q))))(FST rest),SND rest)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    LET_DEF;LET_END_DEF;FST;SND;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC[`x':kexpr`;`x'':kexpr`;`x''':klevel`;
    `x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`;
    `x''''''':(source_nest_kind list#kexpr)list#source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR]);;
let source_nf_execution_theorems=[
 "SOURCE_NFS_EXECUTED_EMPTY",SOURCE_NFS_EXECUTED_EMPTY;
 "SOURCE_NFS_EXECUTED_REKEY",SOURCE_NFS_EXECUTED_REKEY;
 "SOURCE_NFS_EXECUTED_RECORD",SOURCE_NFS_EXECUTED_RECORD;
 "SOURCE_NEST_CTORS_EXECUTION_STEP",SOURCE_NEST_CTORS_EXECUTION_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF EXECUTION VERIFIED] %s\n%!" name)source_nf_execution_theorems;;
