(* The accepted constructor parameter comparison transports the concrete
   raw parameter spine to the prior model's first member. The required raw
   telescope split is derived from the executed checker call. *)
open Con_leche;;
open Source_ctor_prior_parameters;;
open Source_ctor_parameter_exists;;
let SOURCE_CTOR_PARAMETERS_TO_FIRST = prove
 (`!S cval env next out phi q r p isRec cvs p1 first cvTa t lps ni s prop large cv nf checked rho values.
   SetTheory S /\ GradedTransfer S cval env next out /\
   source_callsSound S cval env phi q /\ source_callsSound S next out phi r /\
   source_checkBlockInds q env p isRec=INR(out,cvs,p1) /\ source_nthOption cvs 0=SOME first /\ MEM cvTa cvs /\
   source_checkSumCtor r out out t lps(source_bs_nP p)ni s prop large cv nf cvTa=INR checked ==>
   (source_spineFit S next out phi rho(source_formerParameters(source_bs_nP p)cv)values <=>
    source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`out:kenv`;`out:kenv`;`t:kname`;`lps:kname list`;`source_bs_nP p`;`ni:num`;`s:klevel`;
    `prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`]
    SOURCE_SUM_CTOR_PARAMETER_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `vars:kexpr list`
    (X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_formerParameters(source_bs_nP p)cv=fs` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_PARAMETER_FIELDS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_FIRST_PARAMETERS THEN
  MAP_EVERY EXISTS_TAC[`q:source_calls`;`r:source_calls`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`;`cvTa:constant_val`;
    `t:kname`;`lps:kname list`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
    `checked:constant_val#klevel list`;`rest:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_parameter_transport_theorems=["SOURCE_CTOR_PARAMETERS_TO_FIRST",SOURCE_CTOR_PARAMETERS_TO_FIRST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PARAMETER TRANSPORT VERIFIED] %s\n%!" name)source_ctor_parameter_transport_theorems;;
