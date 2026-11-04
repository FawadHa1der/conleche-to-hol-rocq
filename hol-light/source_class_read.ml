(* Exact recursor class/slot reader from ClassRead.lean. *)
open Con_leche;;
open Source_syntax;;
open Source_iota;;
open Source_canon;;
open Source_list_inst;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_syntax;;
open Source_nest_context;;
let source_class_key_INDUCT,source_class_key_RECURSION = define_type
 "source_class_key = SourceClassKey kname (klevel list) (kexpr list)";;
let SOURCE_CLASS_IND = new_recursive_definition source_class_key_RECURSION
 `!n us args. source_classInd(SourceClassKey n us args)=n`;;
let SOURCE_CLASS_LEVELS = new_recursive_definition source_class_key_RECURSION
 `!n us args. source_classLevels(SourceClassKey n us args)=us`;;
let SOURCE_CLASS_ARGS = new_recursive_definition source_class_key_RECURSION
 `!n us args. source_classArgs(SourceClassKey n us args)=args`;;
let source_class_slot_INDUCT,source_class_slot_RECURSION = define_type
 "source_class_slot = SourceMotive source_class_key | SourceMinor num kname ((num#num)list)";;
let source_class_read_INDUCT,source_class_read_RECURSION = define_type
 "source_class_read = SourceClassRead (source_class_slot list) (num list)";;
let SOURCE_READ_SLOTS = new_recursive_definition source_class_read_RECURSION
 `!slots cs. source_readSlots(SourceClassRead slots cs)=slots`;;
let SOURCE_READ_CLASSES = new_recursive_definition source_class_read_RECURSION
 `!slots cs. source_readClasses(SourceClassRead slots cs)=cs`;;
let SOURCE_DEFAULT_SLOT = new_definition `source_defaultSlot=SourceMotive(SourceClassKey NAnon [] [])`;;
let SOURCE_IS_MOTIVE = new_recursive_definition source_class_slot_RECURSION
 `(!key. source_isMotive(SourceMotive key) <=> T) /\ (!c ctor ihs. source_isMotive(SourceMinor c ctor ihs) <=> F)`;;
let SOURCE_IS_MINOR = new_definition `source_isMinor slot <=> ~source_isMotive slot`;;
let SOURCE_CLASSES = new_definition
 `source_classes rd=source_filterMap(\slot. match slot with SourceMotive key -> SOME key | _ -> NONE)(source_readSlots rd)`;;
let SOURCE_MOTIVE_POSITIONS = new_definition
 `source_motivePositions slots=FILTER(\s. match source_nthOption slots s with SOME(SourceMotive key) -> T | _ -> F)
   (list_of_seq(\i. i)(LENGTH slots))`;;
let SOURCE_MOTIVE_SLOT = new_definition
 `source_motiveSlot rd c=source_nthOption(source_motivePositions(source_readSlots rd))c`;;
let SOURCE_CLASS_OF_MOTIVE = new_definition
 `source_classOfMotiveVar np(motPos:num list)p=if np<=p then source_findIndex(p-np)motPos else NONE`;;
let SOURCE_PI_BINDERS_RESULT = prove
 (`!e. source_piResult e=SND(source_piBinders e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_PI_RESULT;SOURCE_PI_BINDERS;SND] THEN MESON_TAC[]);;
let SOURCE_LAST_OPT = new_definition `source_lastOpt(xs:A list)=source_nthOption(REVERSE xs)0`;;
let SOURCE_CLASS_READ_MINOR = new_definition
 `source_classReadMinor np motPos d dom=
  source_optionBind(source_openPisAtFvars(LENGTH(FST(source_piBinders dom)))dom d)(\q.
   let fvs=FST q in let concl=SND q in
   match getAppFn concl with EFVar p ty ->
    source_optionBind(source_classOfMotiveVar np motPos p)(\c.
    source_optionBind(source_lastOpt(getAppArgs concl))(\a.
     match getAppFn a with EConst ctor us ->
      let ihs=source_filterMap(\j.
       let ty=source_piResult(source_fvarTypeD(source_getDefault fvs j(EBVar 0))) in
       match getAppFn ty with EFVar p' ty' ->
        source_optionBind(source_classOfMotiveVar np motPos p')(\t.
        source_optionBind(source_lastOpt(getAppArgs ty))(\arg.
         match getAppFn arg with EFVar f ft -> if d<=f then SOME(f-d,t) else NONE | _ -> NONE))
       | _ -> NONE)(list_of_seq(\i. i)(LENGTH fvs)) in
      SOME(SourceMinor c ctor ihs)
     | _ -> NONE))
   | _ -> NONE)`;;
let SOURCE_CLASS_READ_SLOTS = new_recursive_definition num_RECURSION
 `(!nPc np motPos d e. source_classReadSlots nPc np 0 motPos d e=SOME []) /\
  (!n nPc np motPos d e. source_classReadSlots nPc np(SUC n)motPos d e=match e with EForall dom body ->
   source_optionBind(match source_piResult dom with ESort s ->
     source_optionBind(source_lastOpt(FST(source_piBinders dom)))(\mdom.
      match getAppFn mdom with EConst i us -> SOME(SourceMotive(SourceClassKey i us(source_take(nPc i)(getAppArgs mdom)))) | _ -> NONE)
     | _ -> source_classReadMinor np motPos d dom)(\slot.
    let motPos'=match slot with SourceMotive key -> APPEND motPos[d-np] | _ -> motPos in
    source_optionBind(source_classReadSlots nPc np n motPos'(SUC d)(source_inst1(EFVar d dom)0 body))(\rest.
     SOME(CONS slot rest))) | _ -> NONE)`;;
let SOURCE_CLASS_READ = new_definition
 `source_classRead np nPc recs=
   source_optionBind(source_nthOption recs 0)(\rc0.
   source_optionBind(source_openPisAtFvars np(cv_type(source_rs_cvR rc0))0)(\q.
   source_optionBind(source_classReadSlots nPc np(source_rs_rP rc0-np)[]np(SND q))(\slots.
   let motPos=source_motivePositions slots in
   source_optionBind(source_optionMapM(\rc.
    source_optionBind(source_openPisAtFvars(SUC(source_rs_mI rc))(cv_type(source_rs_cvR rc))0)(\q.
     match getAppFn(SND q) with EFVar p ty -> source_classOfMotiveVar np motPos p | _ -> NONE))recs)(\cs.
    SOME(SourceClassRead slots cs)))))`;;
let SOURCE_MOTIVE_MINOR_EXCLUSIVE = prove
 (`!slot. ~(source_isMotive slot /\ source_isMinor slot)`,
  REWRITE_TAC[SOURCE_IS_MINOR] THEN MESON_TAC[]);;
let SOURCE_CLASS_READ_SLOTS_LENGTH = prove
 (`!n nPc np motPos d e slots. source_classReadSlots nPc np n motPos d e=SOME slots ==> LENGTH slots=n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_READ_SLOTS;injectivity "option"] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ_SLOTS] THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
    DISCH_THEN(X_CHOOSE_THEN `slot:source_class_slot` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `rest:source_class_slot list` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `LENGTH(rest:source_class_slot list)=n` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[LENGTH]]]);;
let SOURCE_CLASS_READ_NO_RECURSORS = prove
 (`!np nPc. source_classRead np nPc []=NONE`,
  REWRITE_TAC[SOURCE_CLASS_READ;SOURCE_NTH_OPTION;LENGTH;LT;SOURCE_OPTION_BIND]);;
let source_class_read_theorems = [
 "SOURCE_PI_BINDERS_RESULT",SOURCE_PI_BINDERS_RESULT;
 "SOURCE_MOTIVE_MINOR_EXCLUSIVE",SOURCE_MOTIVE_MINOR_EXCLUSIVE;
 "SOURCE_CLASS_READ_SLOTS_LENGTH",SOURCE_CLASS_READ_SLOTS_LENGTH;
 "SOURCE_CLASS_READ_NO_RECURSORS",SOURCE_CLASS_READ_NO_RECURSORS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS READ VERIFIED] %s\n%!" name)source_class_read_theorems;;
