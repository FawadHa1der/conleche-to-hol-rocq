(* Exact source basis name pre-filter and canonical quotient-slot recognition. *)
open Con_leche;;
open Source_basis_syntax;;
open Source_canon;;
open Source_canon_info;;
let SOURCE_FIND_BASIS = new_recursive_definition list_RECURSION
 `(!p:basis_kind->bool. source_findBasis p []=NONE) /\
  (!p k ks. source_findBasis p (CONS k ks)=if p k then SOME k else source_findBasis p ks)`;;
let SOURCE_BASIS_PIN_HIT = new_definition
 `source_basisPinHit block=match source_findBasis
   (\k. MAP ci_name(source_basisDeclarations k)=MAP ci_name block) [BasisEq;BasisNat;BasisEmpty;BasisFalse] with
   NONE -> NONE | SOME k -> if source_canonListFast block (source_basisDeclarations k) then SOME k else NONE`;;
let SOURCE_QUOT_SLOT = new_recursive_definition quot_kind_RECURSION
 `(source_quotSlot QType=0) /\ (source_quotSlot QCtor=1) /\ (source_quotSlot QLift=2) /\
  (source_quotSlot QInd=3) /\ (source_quotSlot QSound=4)`;;
let SOURCE_QUOT_PIN = new_definition
 `source_quotPin k=toConstantVal(EL(source_quotSlot k)(source_basisDeclarations BasisQuot))`;;
let SOURCE_QUOT_PIN_HIT = new_definition
 `source_quotPinHit k cv <=> source_canonValFast cv (source_quotPin k)`;;
let SOURCE_FIND_BASIS_SOME = prove
 (`!ks p k. source_findBasis p ks=SOME k ==> MEM k ks /\ p k`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIND_BASIS; distinctness "option"; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_BASIS_PIN_EXACT = prove
 (`!block k. source_basisPinHit block=SOME k ==>
   MEM k [BasisEq;BasisNat;BasisEmpty;BasisFalse] /\
   MAP ci_name(source_basisDeclarations k)=MAP ci_name block /\
   MAP source_canonInfo block=MAP source_canonInfo(source_basisDeclarations k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BASIS_PIN_HIT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `hit:basis_kind` ASSUME_TAC)
  (ISPEC `source_findBasis (\k. MAP ci_name(source_basisDeclarations k)=MAP ci_name block)
    [BasisEq;BasisNat;BasisEmpty;BasisFalse]` (cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  DISCH_TAC THEN MP_TAC(ISPECL [`[BasisEq;BasisNat;BasisEmpty;BasisFalse]`;
    `\k. MAP ci_name(source_basisDeclarations k)=MAP ci_name block`; `k:basis_kind`] SOURCE_FIND_BASIS_SOME) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CANON_LIST_FAST_EXACT]);;
let SOURCE_QUOT_PIN_EXACT = prove
 (`!k cv. source_quotPinHit k cv <=> source_canonVal cv=source_canonVal(source_quotPin k)`,
  REWRITE_TAC[SOURCE_QUOT_PIN_HIT; SOURCE_CANON_VAL_FAST_EXACT]);;
let SOURCE_QUOT_SLOT_BOUND = prove
 (`!k. source_quotSlot k<LENGTH(source_basisDeclarations BasisQuot)`,
  MATCH_MP_TAC quot_kind_INDUCT THEN REWRITE_TAC[SOURCE_QUOT_SLOT; SOURCE_BASIS_DECLARATIONS; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_QUOT_PIN_SLOTS = prove
 (`source_quotPin QType=toConstantVal q_raw /\ source_quotPin QCtor=toConstantVal q_mkRaw /\
   source_quotPin QLift=toConstantVal q_liftRaw /\ source_quotPin QInd=toConstantVal q_indRaw /\
   source_quotPin QSound=toConstantVal q_soundRaw`,
  REWRITE_TAC[SOURCE_QUOT_PIN; SOURCE_QUOT_SLOT; SOURCE_BASIS_DECLARATIONS; ONE; num_CONV `2`; num_CONV `3`; num_CONV `4`; EL; HD; TL]);;
let SOURCE_QUOT_PIN_SELF = prove
 (`!k. source_quotPinHit k (source_quotPin k)`, REWRITE_TAC[SOURCE_QUOT_PIN_EXACT]);;
let SOURCE_QUOT_SOUND_KIND = prove
 (`source_quotPinHit QSound (toConstantVal q_soundRaw) /\ ~(QSound=QType) /\ ~(QSound=QCtor) /\ ~(QSound=QLift) /\ ~(QSound=QInd)`,
  REWRITE_TAC[SOURCE_QUOT_PIN_EXACT; SOURCE_QUOT_PIN_SLOTS; distinctness "quot_kind"]);;
let SOURCE_BASIS_PIN_SELF = prove
 (`!kind. ~(kind=BasisQuot) ==> source_basisPinHit(source_basisDeclarations kind)=SOME kind`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REWRITE_TAC[distinctness "basis_kind"] THEN
  REWRITE_TAC[SOURCE_BASIS_PIN_HIT; SOURCE_FIND_BASIS; SOURCE_BASIS_DECLARATIONS;
    MAP; SOURCE_BASIS_NAMES; CONS_11; NOT_CONS_NIL; eqName; natName; emptyName; falseName;
    injectivity "kname"; ARITH_EQ; SOURCE_CANON_LIST_FAST_EXACT]);;
let SOURCE_QUOT_WRONG_SLOT = prove
 (`~source_quotPinHit QCtor(source_quotPin QType)`,
  REWRITE_TAC[SOURCE_QUOT_PIN_HIT; SOURCE_QUOT_PIN_SLOTS; SOURCE_CANON_VAL_FAST;
    q_raw; q_mkRaw; toConstantVal; cv_name; quotName; quotMkName;
    injectivity "kname"; distinctness "kname"]);;
let SOURCE_PI_SORT_TELE_LEN = new_recursive_definition expr_RECURSION
 `(!i. source_piSortTeleLen(EBVar i)=NONE) /\
  (!i ty. source_piSortTeleLen(EFVar i ty)=NONE) /\
  (!u. source_piSortTeleLen(ESort u)=SOME 0) /\
  (!n us. source_piSortTeleLen(EConst n us)=NONE) /\
  (!f a. source_piSortTeleLen(EApp f a)=NONE) /\
  (!ty b. source_piSortTeleLen(ELam ty b)=NONE) /\
  (!ty b. source_piSortTeleLen(EForall ty b)=match source_piSortTeleLen b with NONE -> NONE | SOME n -> SOME(SUC n)) /\
  (!ty v b. source_piSortTeleLen(ELet ty v b)=NONE) /\
  (!l. source_piSortTeleLen(ELit l)=NONE) /\
  (!s i e. source_piSortTeleLen(EProj s i e)=NONE)`;;
let SOURCE_IND_PARAM_ENTRY = new_definition
 `source_indParamEntry np ci <=> match ci with
   CIIndAll cv caps -> (match source_piSortTeleLen(cv_type cv) with NONE -> T | SOME n -> np<=n)
   | CICtor cv n nf -> n=np | _ -> T`;;
let SOURCE_IND_PARAMS_OK = new_definition
 `source_indParamsOk np block <=> ALL (source_indParamEntry np) block`;;
let SOURCE_IND_PARAMETERS_CHECKED = prove
 (`!np block. source_indParamsOk np block ==>
   (!cv caps n. MEM(CIIndAll cv caps)block /\ source_piSortTeleLen(cv_type cv)=SOME n ==> np<=n) /\
   (!cv n nf. MEM(CICtor cv n nf)block ==> n=np)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IND_PARAMS_OK; GSYM ALL_MEM] THEN DISCH_TAC THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPEC `CIIndAll cv caps` (ASSUME `!ci. MEM ci block ==> source_indParamEntry np ci`));
    MP_TAC(SPEC `CICtor cv n nf` (ASSUME `!ci. MEM ci block ==> source_indParamEntry np ci`))] THEN
  REWRITE_TAC[SOURCE_IND_PARAM_ENTRY] THEN ASM_REWRITE_TAC[]);;
let source_pins_theorems = [
 "SOURCE_FIND_BASIS_SOME",SOURCE_FIND_BASIS_SOME;
 "SOURCE_BASIS_PIN_EXACT",SOURCE_BASIS_PIN_EXACT;
 "SOURCE_QUOT_PIN_EXACT",SOURCE_QUOT_PIN_EXACT;
 "SOURCE_QUOT_SLOT_BOUND",SOURCE_QUOT_SLOT_BOUND;
 "SOURCE_QUOT_PIN_SLOTS",SOURCE_QUOT_PIN_SLOTS;
 "SOURCE_QUOT_PIN_SELF",SOURCE_QUOT_PIN_SELF;
 "SOURCE_QUOT_SOUND_KIND",SOURCE_QUOT_SOUND_KIND;
 "SOURCE_BASIS_PIN_SELF",SOURCE_BASIS_PIN_SELF;
 "SOURCE_QUOT_WRONG_SLOT",SOURCE_QUOT_WRONG_SLOT;
 "SOURCE_IND_PARAMETERS_CHECKED",SOURCE_IND_PARAMETERS_CHECKED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PINS VERIFIED] %s\n%!" name) source_pins_theorems;;
