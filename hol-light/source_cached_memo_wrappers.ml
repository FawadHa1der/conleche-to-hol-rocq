(* CoreC.memoEI and memoBI at extensional state. A miss stores into the
   state returned by its body, retaining every recursive write. The body
   refinement hypotheses below are local induction rules, not premises in
   the operations or a completed checker endpoint. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_knot;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_cached_memo_updates;;
let SOURCE_CACHED_MEMO_UNARY = new_definition
 `source_cachedMemoUnary lane body d e st=
   match source_modeUnary lane(source_cachedActive st)e with
     SOME value -> INR(value,st)
    | NONE -> source_bind(body d e st)(\answer.
      INR(FST answer,source_cachedSetActive
       (source_modeStoreUnary lane e(FST answer)(source_cachedActive(SND answer)))(SND answer)))`;;
let SOURCE_CACHED_MEMO_BINARY = new_definition
 `source_cachedMemoBinary body d a b st=
   match source_modeBinary(source_cachedActive st)(a,b) with
     SOME value -> INR(value,st)
    | NONE -> source_bind(body d a b st)(\answer.
      INR(FST answer,source_cachedSetActive
       (source_modeStoreBinary a b(FST answer)(source_cachedActive(SND answer)))(SND answer)))`;;
let SOURCE_CACHED_MEMO_UNARY_RUN = prove
 (`!lane body d e st value next.
   source_cachedMemoUnary lane body d e st=INR(value,next) <=>
   (source_modeUnary lane(source_cachedActive st)e=SOME value /\ next=st) \/
   (source_modeUnary lane(source_cachedActive st)e=NONE /\
    ?after. body d e st=INR(value,after) /\
     next=source_cachedSetActive(source_modeStoreUnary lane e value(source_cachedActive after))after)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MEMO_UNARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeUnary lane(source_cachedActive st)e`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:kexpr` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:kexpr`) (SYM written)))))])g));;
let SOURCE_CACHED_MEMO_BINARY_RUN = prove
 (`!body d a b st value next.
   source_cachedMemoBinary body d a b st=INR(value,next) <=>
   (source_modeBinary(source_cachedActive st)(a,b)=SOME value /\ next=st) \/
   (source_modeBinary(source_cachedActive st)(a,b)=NONE /\
    ?after. body d a b st=INR(value,after) /\
     next=source_cachedSetActive(source_modeStoreBinary a b value(source_cachedActive after))after)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MEMO_BINARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeBinary(source_cachedActive st)(a,b)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:bool` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:bool`) (SYM written)))))])g));;
let SOURCE_CACHED_MEMO_UNARY_FROM_BODY = prove
 (`!lane mode env body d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\ source_frame d e /\
   (!answer after. body d e st=INR(answer,after) ==>
     source_cachedOK mode env after /\
     ?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR answer) /\
   source_cachedMemoUnary lane body d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(source_modeUnary lane(source_cachedActive st)e=SOME value /\ next=st) \/
    (source_modeUnary lane(source_cachedActive st)e=NONE /\
     ?after. body d e st=INR(value,after) /\
      next=source_cachedSetActive(source_modeStoreUnary lane e value(source_cachedActive after))after)`
   DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_MEMO_UNARY_RUN];
    ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_FRAME;SOURCE_CACHED_UNARY_HIT;SOURCE_CACHED_UNARY_FRAMES];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      ?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR value`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `?fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNARY_KNOT_SUC];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_STORE_UNARY_BODY;SOURCE_CACHED_UNARY_FRAMES]]);;
let SOURCE_CACHED_MEMO_BINARY_FROM_BODY = prove
 (`!mode env body d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   (!answer after. body d a b st=INR(answer,after) ==>
     source_cachedOK mode env after /\
     ?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR answer) /\
   source_cachedMemoBinary body d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel. source_call_defeq(source_pureKnot mode fuel)env d a b=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(source_modeBinary(source_cachedActive st)(a,b)=SOME value /\ next=st) \/
    (source_modeBinary(source_cachedActive st)(a,b)=NONE /\
     ?after. body d a b st=INR(value,after) /\
      next=source_cachedSetActive(source_modeStoreBinary a b value(source_cachedActive after))after)`
   DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_MEMO_BINARY_RUN];
    ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_FRAME;SOURCE_CACHED_BINARY_HIT];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      ?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR value`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_STORE_BINARY_BODY;SOURCE_KNOT_DEFEQ_SLOT]]);;
let source_cached_memo_wrappers_theorems=[
 "SOURCE_CACHED_MEMO_UNARY_RUN",SOURCE_CACHED_MEMO_UNARY_RUN;
 "SOURCE_CACHED_MEMO_BINARY_RUN",SOURCE_CACHED_MEMO_BINARY_RUN;
 "SOURCE_CACHED_MEMO_UNARY_FROM_BODY",SOURCE_CACHED_MEMO_UNARY_FROM_BODY;
 "SOURCE_CACHED_MEMO_BINARY_FROM_BODY",SOURCE_CACHED_MEMO_BINARY_FROM_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED MEMO WRAPPERS VERIFIED] %s\n%!" name)source_cached_memo_wrappers_theorems;;
