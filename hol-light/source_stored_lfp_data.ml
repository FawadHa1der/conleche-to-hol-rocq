(* Stored block data retains raw telescopes and the frozen interpretation
   used to build them.  Operators and injections remain explicit data:
   builtin Nat and zero-field families are not replaced by tagged tuples. *)
open Con_leche;;
open Set_theory_tuple;;
open Source_ctor_access;;
open Source_member_holes;;
let source_lfp_datum_INDUCT,source_lfp_datum_RECURSION=define_type
 "source_lfp_datum = SourceLfpDatum (kname list) (kname list) num klevel (kexpr list) (num->kexpr list) (num->kexpr list) ((kname->num)->num->num) (num->(kexpr list)list) (num->(kexpr list)list) (num->kname list) kenv (kname->(kname->num)->V) ((kname->num)->(num->V)->(num->V)->num->V) ((kname->num)->num->num->V list->V)";;
let SOURCE_LFP_NAMES = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpNames(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x0`;;
let SOURCE_LFP_LPARAMS = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpLparams(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x1`;;
let SOURCE_LFP_WIDTH = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpWidth(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x2`;;
let SOURCE_LFP_SORT = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpSort(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x3`;;
let SOURCE_LFP_PARAMS = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpParams(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x4`;;
let SOURCE_LFP_OWNPARAMS = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpOwnParams(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x5`;;
let SOURCE_LFP_INDICES = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpIndices(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x6`;;
let SOURCE_LFP_INDEXLEVEL = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpIndexLevel(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x7`;;
let SOURCE_LFP_FIELDS = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpFields(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x8`;;
let SOURCE_LFP_RESULTS = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpResults(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x9`;;
let SOURCE_LFP_CTORNAMES = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpCtorNames(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x10`;;
let SOURCE_LFP_FROZENENV = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpFrozenEnv(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x11`;;
let SOURCE_LFP_FROZENVALUES = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpFrozenValues(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x12`;;
let SOURCE_LFP_OPERATOR = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpOperator(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x13`;;
let SOURCE_LFP_INJECTION = new_recursive_definition source_lfp_datum_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14. source_lfpInjection(SourceLfpDatum x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)=x14`;;
let SOURCE_LFP_MEMBERS = new_definition `source_lfpMembers D=LENGTH(source_lfpNames D)`;;
let SOURCE_LFP_LEVEL = new_definition `source_lfpLevel D phi=Level_eval phi(source_lfpSort D)`;;
let SOURCE_LFP_INDEX_SPACE = new_definition
 `source_lfpIndexSpace S D phi params=(\m.
   source_fieldTower S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params
    (source_lfpIndexLevel D phi m)(source_lfpIndices D m))`;;
let SOURCE_LFP_FRAME = new_definition
 `source_lfpFrame S D phi params X=
   source_consValues(source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X)params`;;
let SOURCE_LFP_CARRIER = new_definition
 `source_lfpCarrier S D phi params=c_lfpTuple(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (source_lfpIndexSpace S D phi params)(source_lfpOperator D phi params)`;;
let SOURCE_LFP_PARAM_SAT = new_definition
 `source_lfpParamSat S D phi params <=> ?base values.
   params=source_consValues values base /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpParams D)values`;;
let SOURCE_LFP_FIT = new_definition
 `source_lfpFit S D phi params X m idx j xs <=> ?fs.
   source_ctorFitsAt S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpIndexLevel D phi)
    (source_lfpFrame S D phi params)(source_lfpFields D)(source_lfpResults D)X m idx j fs xs`;;
let SOURCE_LFP_CARRIER_TYPED = prove
 (`!S D phi params. SetTheory S ==>
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (source_lfpIndexSpace S D phi params)(source_lfpCarrier S D phi params)`,
  REWRITE_TAC[SOURCE_LFP_CARRIER;SET_THEORY] THEN MESON_TAC[C_LFPTUPLE_MEM]);;
let SOURCE_LFP_PARAMS_FITTED = prove
 (`!S D phi base values.
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpParams D)values ==>
   source_lfpParamSat S D phi(source_consValues values base)`,
  REWRITE_TAC[SOURCE_LFP_PARAM_SAT] THEN MESON_TAC[]);;
let SOURCE_LFP_FRAME_LENGTH = prove
 (`!S D phi params X.
   LENGTH(source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X)=source_lfpMembers D`,
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH]);;
let source_stored_lfp_data_theorems=[
 "SOURCE_LFP_CARRIER_TYPED",SOURCE_LFP_CARRIER_TYPED;
 "SOURCE_LFP_PARAMS_FITTED",SOURCE_LFP_PARAMS_FITTED;
 "SOURCE_LFP_FRAME_LENGTH",SOURCE_LFP_FRAME_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP DATA VERIFIED] %s\n%!" name)source_stored_lfp_data_theorems;;
