(* Operational arity and empty-rule facts for the actual stored recursor
   dispatcher. No semantic service or additional runtime guard is used. *)
open Con_leche;;
open Source_iota_facts;;
open Source_major;;
let SOURCE_STORED_RECURSOR_RUN = prove
 (`!mode calls env d e out c us cv mI rP rules.
   Env_find env c=SOME(CIRec cv mI rP rules) /\ getAppFn e=EConst c us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH(getAppArgs e)=mI+1 /\
   ?major. source_prepareMajor mode calls env d c rules(source_nth mI(getAppArgs e))=INR major /\
    source_iotaPrepared mode calls env d cv mI rP rules us(getAppArgs e)major=INR(SOME out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_runIota mode calls env d e=INR(SOME out)` THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':kname`(X_CHOOSE_THEN `us':klevel list`(X_CHOOSE_THEN `cv':constant_val`
    (X_CHOOSE_THEN `mI':num`(X_CHOOSE_THEN `rP':num`(X_CHOOSE_THEN `rules':rec_rule list`
     (X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `c':kname=c /\ us':klevel list=us` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `cv':constant_val=cv /\ mI':num=mI /\ rP':num=rP /\ rules':rec_rule list=rules`
    (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ASM_MESON_TAC[]]);;
let SOURCE_STORED_RECURSOR_ARITY = prove
 (`!mode calls env d e out c us cv mI rP rules.
   Env_find env c=SOME(CIRec cv mI rP rules) /\ getAppFn e=EConst c us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH(getAppArgs e)=mI+1`,
  MESON_TAC[SOURCE_STORED_RECURSOR_RUN]);;
let SOURCE_LEVEL_LIST_LENGTH_TWO = prove
 (`!us:klevel list. LENGTH us=2 <=> ?u v. us=[u;v]`,
  REWRITE_TAC[num_CONV `2`;ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_EXPR_LIST_LENGTH_FIVE = prove
 (`!xs:kexpr list. LENGTH xs=5 <=> ?a b c d e. xs=[a;b;c;d;e]`,
  REWRITE_TAC[num_CONV `5`;num_CONV `4`;num_CONV `3`;num_CONV `2`;ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_EXPR_LIST_LENGTH_SIX = prove
 (`!xs:kexpr list. LENGTH xs=6 <=> ?a b c d e f. xs=[a;b;c;d;e;f]`,
  REWRITE_TAC[num_CONV `6`;num_CONV `5`;num_CONV `4`;num_CONV `3`;num_CONV `2`;ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_IOTA_NO_RULES = prove
 (`!mode calls env d cv mI rP us args major out.
   ~(source_iotaPrepared mode calls env d cv mI rP [] us args major=INR(SOME out))`,
  REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS;SOURCE_FIND_REC_RULE;distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_EMPTY_RECURSOR_NO_RUN = prove
 (`!mode calls env d e out c us cv mI rP.
   Env_find env c=SOME(CIRec cv mI rP []) /\ getAppFn e=EConst c us ==>
   ~(source_runIota mode calls env d e=INR(SOME out))`,
  MESON_TAC[SOURCE_STORED_RECURSOR_RUN;SOURCE_IOTA_NO_RULES]);;
let source_rec_dispatch_theorems = [
 "SOURCE_STORED_RECURSOR_RUN",SOURCE_STORED_RECURSOR_RUN;
 "SOURCE_STORED_RECURSOR_ARITY",SOURCE_STORED_RECURSOR_ARITY;
 "SOURCE_LEVEL_LIST_LENGTH_TWO",SOURCE_LEVEL_LIST_LENGTH_TWO;
 "SOURCE_EXPR_LIST_LENGTH_FIVE",SOURCE_EXPR_LIST_LENGTH_FIVE;
 "SOURCE_EXPR_LIST_LENGTH_SIX",SOURCE_EXPR_LIST_LENGTH_SIX;
 "SOURCE_IOTA_NO_RULES",SOURCE_IOTA_NO_RULES;
 "SOURCE_EMPTY_RECURSOR_NO_RUN",SOURCE_EMPTY_RECURSOR_NO_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC DISPATCH VERIFIED] %s\n%!" name)source_rec_dispatch_theorems;;
