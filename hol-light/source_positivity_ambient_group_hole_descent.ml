(* Current and inherited hole leaves now yield the actual own-or-G
   branch at the fitted semantic index spine of the selected call. *)
open Con_leche;;
open Source_positivity_ambient_group_hole_admissible;;
open Source_hole_leaf_descent;;
open Source_positivity_ambient_values;;
open Set_model_nested_kit;;
let SOURCE_POS_AMBIENT_GROUP_HOLE_DESCENT = prove
 (`!S cval env phi rootPhi ctx base blocks current rows initial dt target b prog us ds grp sigma params X G xs
   slot h owner m d candidate leaf ty indices y.
   SetTheory S /\ source_posAncestor rows b=prog /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows b)env cval /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames(source_posDatum blocks current rows b))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b))
    (source_lfpWidth(source_posDatum blocks current rows b))
    (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)params)X /\
   (!m. m<source_lfpWidth(source_posDatum blocks current rows b) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows b))
     (source_lfpFrozenEnv(source_posDatum blocks current rows b))(source_posAmbientLevels blocks current rows phi rootPhi b)
     params(source_posTrueFrame S cval env phi ctx rows initial dt target b)
     (source_lfpIndices(source_posDatum blocks current rows b)m)) /\
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=SOME h /\
   owner=(if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows b slot else b) /\
   m=source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h)) /\
   d=source_hiAt ctx(LENGTH prog)+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
     (source_posAmbientLevels blocks current rows phi rootPhi b)params X grp)sigma) /\
   getAppFn leaf=EFVar slot ty /\
   indices=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) /\
   source_spineFit S(source_lfpFrozenValues(source_posDatum blocks current rows owner))
    (source_lfpFrozenEnv(source_posDatum blocks current rows owner))(source_posAmbientLevels blocks current rows phi rootPhi owner)
    (source_posTrueFrame S cval env phi ctx rows initial dt target owner)
    (source_lfpIndices(source_posDatum blocks current rows owner)m)indices /\
   st_mem S y(interp S cval env(source_readAt d leaf)phi candidate) ==>
   let index=source_tupW S(source_lfpIndexLevel(source_posDatum blocks current rows owner)
    (source_posAmbientLevels blocks current rows phi rootPhi owner)m)indices in
   G owner m index y \/
   (owner=b /\ m<source_lfpWidth(source_posDatum blocks current rows b) /\
    st_mem S index(source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)
      (source_posTrueFrame S cval env phi ctx rows initial dt target b)m) /\
    st_mem S y(st_app S(X m)index))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;
   `base:kexpr list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;
   `initial:num->V`;`dt:num`;`target:num->V`;`b:num`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
   `grp:(kname#kexpr)list`;`sigma:num->V`;`params:num->V`;`X:num->V`;`G:num->num->V->V->bool`;`xs:V list`]
   SOURCE_POS_AMBIENT_GROUP_HOLE_ADMISSIBLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPECL[`slot:num`;`h:source_nest_hole`])] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;
   GSYM(ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b)`);
   GSYM(ASSUME `m=source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h))`);
   GSYM(ASSUME `d=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)+LENGTH(xs:V list)`);
   GSYM(ASSUME `candidate=source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
     (source_posAmbientLevels blocks current rows phi rootPhi b)params X grp)sigma)`)] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`leaf:kexpr`;
   `slot:num`;`ty:kexpr`;`candidate:num->V`;`source_posDatum blocks current rows owner`;
   `source_posAmbientLevels blocks current rows phi rootPhi owner`;`source_posTrueFrame S cval env phi ctx rows initial dt target owner`;
   `owner:num`;`m:num`;`c_nestAddOwn(st_core S)G b(source_lfpWidth(source_posDatum blocks current rows b))
    (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)
      (source_posTrueFrame S cval env phi ctx rows initial dt target b))X`;`indices:V list`;`y:V`]
   SOURCE_ADMISSIBLE_HOLE_LEAF_DESCENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[C_NEST_ADD_OWN;GSYM st_mem;GSYM st_app]]);;
let source_positivity_ambient_group_hole_descent_theorems=["SOURCE_POS_AMBIENT_GROUP_HOLE_DESCENT",SOURCE_POS_AMBIENT_GROUP_HOLE_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT GROUP HOLE DESCENT VERIFIED] %s\n%!" name)source_positivity_ambient_group_hole_descent_theorems;;
