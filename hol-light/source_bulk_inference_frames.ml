(* Actual frame propagation for the bulk telescope's next recursive
   call. These are derived from the concrete substituted binder, not
   extra recursive-call frame assumptions in an operational rule. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_io;;
open Source_io_app;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_abstract_range;;
let SOURCE_BULK_LAM_OPEN_FRAME = prove
 (`!d acc ty body.
   source_frame d(source_instantiateList(REVERSE acc)(ELam ty body)0) ==>
   source_frame d(source_instantiateList(REVERSE acc)ty 0) /\
   source_frame(SUC d)(source_instantiateList
    (REVERSE(APPEND acc[EFVar d(source_instantiateList(REVERSE acc)ty 0)]))body 0)`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_LAM;SOURCE_FRAME_LAM;
   SOURCE_REVERSED_ACCUMULATOR_PUSH] THEN MESON_TAC[SOURCE_FRAME_OPEN]);;
let SOURCE_BULK_PI_OPEN_FRAME = prove
 (`!d acc ty body.
   source_frame d(source_instantiateList(REVERSE acc)(EForall ty body)0) ==>
   source_frame d(source_instantiateList(REVERSE acc)ty 0) /\
   source_frame(SUC d)(source_instantiateList
    (REVERSE(APPEND acc[EFVar d(source_instantiateList(REVERSE acc)ty 0)]))body 0)`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_FRAME_PI_PARTS;
   SOURCE_REVERSED_ACCUMULATOR_PUSH] THEN MESON_TAC[SOURCE_FRAME_OPEN]);;
let SOURCE_BULK_PI_ARGUMENT_FRAME = prove
 (`!d acc ty body a.
   source_frame d(source_instantiateList(REVERSE acc)(EForall ty body)0) /\ source_frame d a ==>
   source_frame d(source_instantiateList(REVERSE acc)ty 0) /\
   source_frame d(source_instantiateList(REVERSE(APPEND acc[a]))body 0)`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_FRAME_PI_PARTS;
   SOURCE_REVERSED_ACCUMULATOR_PUSH] THEN MESON_TAC[SOURCE_FRAME_INSTANTIATE]);;
let SOURCE_ABSTRACT_RANGE_SCOPED = prove
 (`!k e d c. source_wscoped(d+k)e ==> source_wscoped d(source_abstractRange d k c e)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;SOURCE_ABSTRACT_RANGE_ZERO];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT_RANGE_SUCCESSOR] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ABSTRACT_WSCOPED THEN
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[ADD_CLAUSES])]);;
let SOURCE_ABSTRACT_RANGE_BOUND = prove
 (`!k e d c. source_bvarBound e<=c ==>
   source_bvarBound(source_abstractRange d k c e)<=c+k`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;SOURCE_ABSTRACT_RANGE_ZERO];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT_RANGE_SUCCESSOR] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `c+SUC k=SUC c+k`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ABSTRACT_BOUND THEN ASM_REWRITE_TAC[]]);;
let SOURCE_ABSTRACT_RANGE_LEAVES = prove
 (`!k e d c. source_leavesBounded e ==>
   source_leavesBounded(source_abstractRange d k c e)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ABSTRACT_RANGE_ZERO];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT_RANGE_SUCCESSOR] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_LEAVES_BOUNDED_SUB THEN EXISTS_TAC `e:kexpr` THEN
    ASM_REWRITE_TAC[SOURCE_ABSTRACT_SUB]]);;
let SOURCE_BULK_LEAF_CLOSE_FRAME = prove
 (`!k e d. source_frame(d+k)e ==>
   source_wscoped d(source_abstractRange d k 0 e) /\
   source_bvarBound(source_abstractRange d k 0 e)<=k /\
   source_leavesBounded(source_abstractRange d k 0 e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_SCOPED THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`k:num`;`e:kexpr`;`d:num`;`0`] SOURCE_ABSTRACT_RANGE_BOUND) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES];
    MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_LEAVES THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_bulk_inference_frames_theorems=[
 "SOURCE_BULK_LAM_OPEN_FRAME",SOURCE_BULK_LAM_OPEN_FRAME;
 "SOURCE_BULK_PI_OPEN_FRAME",SOURCE_BULK_PI_OPEN_FRAME;
 "SOURCE_BULK_PI_ARGUMENT_FRAME",SOURCE_BULK_PI_ARGUMENT_FRAME;
 "SOURCE_ABSTRACT_RANGE_SCOPED",SOURCE_ABSTRACT_RANGE_SCOPED;
 "SOURCE_ABSTRACT_RANGE_BOUND",SOURCE_ABSTRACT_RANGE_BOUND;
 "SOURCE_ABSTRACT_RANGE_LEAVES",SOURCE_ABSTRACT_RANGE_LEAVES;
 "SOURCE_BULK_LEAF_CLOSE_FRAME",SOURCE_BULK_LEAF_CLOSE_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BULK INFERENCE FRAMES VERIFIED] %s\n%!" name)source_bulk_inference_frames_theorems;;
