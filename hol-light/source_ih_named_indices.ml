(* The actual generated IH indices of a named nested leaf have exactly
   the candidate-frame readings used by that leaf's stored carrier. *)
open Con_leche;;
open Source_ih_restored_indices;;
open Source_leaf_index_reading;;
let SOURCE_IH_NAMED_INDEX_VALUES = prove
 (`!S cval env phi depth target g t k walked od ys indices tele rawLeaf params name us rawName rawLevels field actual
    f leaf d rho candidate names lo hi leafName leafLevels np.
   source_ihParts g t k walked od=SOME(ys,indices) /\
   source_stripPis k walked=SOME(tele,rawLeaf) /\ getAppFn rawLeaf=EConst rawName rawLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
    (mkAppN(EConst name us)(APPEND params
     (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs rawLeaf))))) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) /\
   source_partialImages S cval env phi f d depth rho target /\
   source_agreeOff(source_closedHoles d lo hi)rho candidate /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\
   getAppFn leaf=EConst leafName leafLevels /\ LENGTH params=np /\
   ALL(\e. ~source_nestOcc names lo hi e)(source_drop np(getAppArgs leaf)) ==>
   MAP(\a. interp S cval env(source_readAt depth a)phi target)indices=
    MAP(\a. interp S cval env(source_readAt d a)phi candidate)(source_drop np(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `MAP(\a. interp S cval env(source_readAt depth a)phi target)
     (source_drop(LENGTH(params:kexpr list))(getAppArgs(source_replaceFVars f leaf)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_RESTORED_INDEX_VALUES THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`k:num`;`walked:kexpr`;`od:num`;`ys:kexpr list`;
     `tele:kexpr list`;`rawLeaf:kexpr`;`name:kname`;`us:klevel list`;`rawName:kname`;`rawLevels:klevel list`;
     `field:kexpr`;`actual:kexpr`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESTORED_NAMED_INDEX_READING THEN
    MAP_EVERY EXISTS_TAC[`rho:num->V`;`names:kname list`;`lo:num`;`hi:num`;`leafName:kname`;`leafLevels:klevel list`] THEN
    ASM_REWRITE_TAC[]]);;
let source_ih_named_indices_theorems=["SOURCE_IH_NAMED_INDEX_VALUES",SOURCE_IH_NAMED_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IH NAMED INDICES VERIFIED] %s\n%!" name)source_ih_named_indices_theorems;;
