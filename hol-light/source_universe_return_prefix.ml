(* Universe instantiation preserves matched constructor parameter prefixes,
   including the exact instantiated constant level vector. *)
open Con_leche;;
open Source_universe_telescope;;
open Source_return_prefix;;
let SOURCE_LEVELS_NEST_PHS = prove
 (`!n ks us. MAP(source_instantiateLevels ks us)(source_nestPhs n)=source_nestPhs n`,
  REWRITE_TAC[SOURCE_NEST_PHS;GSYM MAP_o;o_DEF;SOURCE_INSTANTIATELEVELS;UC_SUBST]);;
let SOURCE_LEVELS_MKAPPN = prove
 (`!args f ks us. source_instantiateLevels ks us(mkAppN f args)=
   mkAppN(source_instantiateLevels ks us f)(MAP(source_instantiateLevels ks us)args)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;MAP;SOURCE_INSTANTIATELEVELS]);;
let SOURCE_LEVELS_PH_APP = prove
 (`!n b e name ls ks us. source_phApp b e n=SOME(name,ls) ==>
   source_phApp b(source_instantiateLevels ks us e)n=SOME(name,MAP(uc_subst ks us)ls)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;SOURCE_INSTANTIATELEVELS;distinctness "option";injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;SOURCE_INSTANTIATELEVELS;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS;distinctness "option"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_LEVELS_RETURN_PREFIX = prove
 (`!np e name ls ks us. source_returnPrefix np e=SOME(name,ls) ==>
   source_returnPrefix np(source_instantiateLevels ks us e)=SOME(name,MAP(uc_subst ks us)ls)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RETURN_PREFIX;SOURCE_LEVELS_APP_PARTS;SOURCE_TAKE_MAP;
    GSYM SOURCE_LEVELS_MKAPPN] THEN MATCH_ACCEPT_TAC(SPECL[`np:num`;`0`;
     `mkAppN(getAppFn e)(source_take np(getAppArgs e))`;`name:kname`;`ls:klevel list`;`ks:kname list`;`us:klevel list`]
      SOURCE_LEVELS_PH_APP));;
let source_universe_return_prefix_theorems=[
 "SOURCE_LEVELS_NEST_PHS",SOURCE_LEVELS_NEST_PHS;
 "SOURCE_LEVELS_MKAPPN",SOURCE_LEVELS_MKAPPN;
 "SOURCE_LEVELS_PH_APP",SOURCE_LEVELS_PH_APP;
 "SOURCE_LEVELS_RETURN_PREFIX",SOURCE_LEVELS_RETURN_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE UNIVERSE RETURN PREFIX VERIFIED] %s\n%!" name)source_universe_return_prefix_theorems;;
