(* Eq.rec uses its actual stored universe/argument arity before the checked
   K-rule execution law. False and Empty have no possible selected rule. *)
open Con_leche;;
open Source_rec_dispatch;;
open Source_eq_reduction;;
let SOURCE_EQ_RUN_SHAPE = prove
 (`!mode calls env d e out us. Env_find env eqRecName=SOME e_recRaw /\ getAppFn e=EConst eqRecName us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   ?u v A x m r y h. us=[v;u] /\ e=mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`eqRecName`;
    `us:klevel list`;`toConstantVal e_recRaw`;`5`;`4`;`[source_eqRule]`]SOURCE_STORED_RECURSOR_ARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_EQ_RULE;e_recRaw;toConstantVal;HD];ALL_TAC] THEN
  REWRITE_TAC[e_recRaw;toConstantVal;cv_lparams;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  UNDISCH_TAC `LENGTH(us:klevel list)=2` THEN REWRITE_TAC[SOURCE_LEVEL_LIST_LENGTH_TWO] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `u:klevel` ASSUME_TAC)) THEN
  UNDISCH_TAC `LENGTH(getAppArgs e)=6` THEN REWRITE_TAC[SOURCE_EXPR_LIST_LENGTH_SIX] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `x:kexpr`(X_CHOOSE_THEN `m:kexpr`
    (X_CHOOSE_THEN `r:kexpr`(X_CHOOSE_THEN `y:kexpr`(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC[`u:klevel`;`v:klevel`;`A:kexpr`;`x:kexpr`;`m:kexpr`;`r:kexpr`;`y:kexpr`;`h:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `e:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_EQ_DISPATCH_SOUND = prove
 (`!S cval env phi mode calls d e out us. SetTheory S /\ EnvModel_pred S env cval /\ EqInterpretation S env cval /\
   getAppFn e=EConst eqRecName us /\ source_runIota mode calls env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`us:klevel list`]SOURCE_EQ_RUN_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[EQ_INTERPRETATION];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `x:kexpr`
    (X_CHOOSE_THEN `m:kexpr`(X_CHOOSE_THEN `r:kexpr`(X_CHOOSE_THEN `y:kexpr`(X_CHOOSE_THEN `h:kexpr` STRIP_ASSUME_TAC)))))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_EQ_RUN_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`calls:source_calls`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_FALSE_RECURSOR_NO_RUN = prove
 (`!mode calls env d e out us. Env_find env falseRecName=SOME z_falseRec /\ getAppFn e=EConst falseRecName us ==>
   ~(source_runIota mode calls env d e=INR(SOME out))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_EMPTY_RECURSOR_NO_RUN THEN
  MAP_EVERY EXISTS_TAC[`falseRecName`;`us:klevel list`;`toConstantVal z_falseRec`;`1`;`1`] THEN
  ASM_REWRITE_TAC[z_falseRec;z_recRaw;toConstantVal]);;
let SOURCE_EMPTY_RECURSOR_NO_FIRE = prove
 (`!mode calls env d e out us. Env_find env emptyRecName=SOME z_emptyRec /\ getAppFn e=EConst emptyRecName us ==>
   ~(source_runIota mode calls env d e=INR(SOME out))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_EMPTY_RECURSOR_NO_RUN THEN
  MAP_EVERY EXISTS_TAC[`emptyRecName`;`us:klevel list`;`toConstantVal z_emptyRec`;`1`;`1`] THEN
  ASM_REWRITE_TAC[z_emptyRec;z_recRaw;toConstantVal]);;
let source_eq_dispatch_theorems = [
 "SOURCE_EQ_RUN_SHAPE",SOURCE_EQ_RUN_SHAPE;
 "SOURCE_EQ_DISPATCH_SOUND",SOURCE_EQ_DISPATCH_SOUND;
 "SOURCE_FALSE_RECURSOR_NO_RUN",SOURCE_FALSE_RECURSOR_NO_RUN;
 "SOURCE_EMPTY_RECURSOR_NO_FIRE",SOURCE_EMPTY_RECURSOR_NO_FIRE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE EQ DISPATCH VERIFIED] %s\n%!" name)source_eq_dispatch_theorems;;
