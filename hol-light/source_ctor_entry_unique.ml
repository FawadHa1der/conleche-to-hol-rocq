(* Source constructor-name uniqueness identifies the complete normalized
   record chosen by the executable first-match lookup. *)
open Con_leche;;
open Source_ctor_entry_keys;;
open Source_ctor_installed_heads;;
open Source_ctor_entry_counts;;
let SOURCE_NODUP_KEY_INJECTIVE = prove
 (`!xs:A list. !key:A->kname. !x y. source_nameNodup(MAP key xs) /\ MEM x xs /\ MEM y xs /\ key x=key y ==> x=y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;SOURCE_NAME_NODUP;MEM] THEN ASM_MESON_TAC[MEM_MAP]);;
let SOURCE_FIND_UNIQUE_MEMBER = prove
 (`!xs:A list. !P e. MEM e xs /\ P e /\ (!x. MEM x xs /\ P x ==> x=e) ==> source_find P xs=SOME e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_FIND] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_CTOR_EXACT_SELECTION = prove
 (`!p outs cv m j nf closed.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIND_UNIQUE_MEMBER THEN ASM_REWRITE_TAC[FST] THEN
  X_GEN_TAC `x:constant_val#num#num#num#kexpr` THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NODUP_KEY_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC[`source_recordedCtorEntries p(outs:((source_nest_kind list#kexpr)list)list)`;
    `\e:constant_val#num#num#num#kexpr. cv_name(FST e)`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_ENTRY_KEYS;FST]);;
let SOURCE_INSTALLED_CTOR_EXACT_HEAD = prove
 (`!S cval env next out ctx iws p outs cv nf phi us m j closed.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us=
   source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INSTALLED_CTOR_SELECTED_HEAD THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`m:num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CTOR_ENTRY_STORED;SOURCE_RECORDED_CTOR_EXACT_SELECTION]);;
let source_ctor_entry_unique_theorems=[
 "SOURCE_NODUP_KEY_INJECTIVE",SOURCE_NODUP_KEY_INJECTIVE;
 "SOURCE_FIND_UNIQUE_MEMBER",SOURCE_FIND_UNIQUE_MEMBER;
 "SOURCE_RECORDED_CTOR_EXACT_SELECTION",SOURCE_RECORDED_CTOR_EXACT_SELECTION;
 "SOURCE_INSTALLED_CTOR_EXACT_HEAD",SOURCE_INSTALLED_CTOR_EXACT_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY UNIQUE VERIFIED] %s\n%!" name)source_ctor_entry_unique_theorems;;
