(* Nested container frames and the exact active/accepted-key gates. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
open Source_inference;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_fields;;
let SOURCE_NEST_BLOCK_OF = new_definition
 `source_nestBlockOf ctx c=match source_ctxFind ctx c with SOME(CIIndAll cv caps) -> caps_all caps | _ -> []`;;
let SOURCE_ERASE_NAME_DUPS_GO = new_recursive_definition list_RECURSION
 `(!acc:kname list. source_eraseNameDupsGo acc []=acc) /\
  (!n names acc. source_eraseNameDupsGo acc(CONS n names)=source_eraseNameDupsGo(if MEM n acc then acc else APPEND acc[n])names)`;;
let SOURCE_ERASE_NAME_DUPS = new_definition `source_eraseNameDups names=source_eraseNameDupsGo [] names`;;
let SOURCE_NEST_FRAME_MATES = new_definition
 `source_nestFrameMates ctx c=FILTER(\n. ~(n=c))(source_eraseNameDups(source_nestBlockOf ctx c))`;;
let SOURCE_NEST_ARITY = new_definition
 `source_nestArity ctx c=match source_ctxFind ctx c with SOME(CIIndAll cv caps) -> LENGTH(FST(source_piBinders(cv_type cv))) | _ -> 0`;;
let SOURCE_NEST_GROW_GROUP = new_recursive_definition list_RECURSION
 `(!ctx hi us ds grp. source_nestGrowGroup ctx hi us ds [] grp=INR grp) /\
  (!c cs ctx hi us ds grp. source_nestGrowGroup ctx hi us ds(CONS c cs)grp=
   source_bind(source_nestInstType ctx hi(SourceNestKey c us ds))(\q.
    source_nestGrowGroup ctx hi us ds cs(APPEND grp[(c,SND q)])))`;;
let SOURCE_NEST_ACCEPT_GROUP = new_recursive_definition list_RECURSION
 `(!us ds keys. source_nestAcceptGroup us ds [] keys=keys) /\
  (!p rest us ds keys. source_nestAcceptGroup us ds(CONS(p:kname#kexpr)rest)keys=
   let k=SourceNestKey(FST p)us ds in
   source_nestAcceptGroup us ds rest(if EX(source_nestKeyEq k)keys then keys else APPEND keys[k]))`;;
let SOURCE_MAP_IDX = new_definition
 `source_mapIdx(f:num->A->B)(xs:A list)=MAP(\p. f(FST p)(SND p))(source_zip(list_of_seq(\i. i)(LENGTH xs))xs)`;;
let SOURCE_NEST_FRAME = new_definition
 `source_nestFrame ctx r env rec prog hi us ds np grp st=
  source_bind(source_call_infer r env hi(mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds))(\unused.
   let prog'=APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog in
   source_bind(source_nestGroupCtors ctx np(MAP FST grp))(\cs.
   source_bind(source_nestCtors ctx r env(\unused. rec)prog'(hi+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cs st)(\q. INR(SND q))))`;;
let SOURCE_ROOT_PARAMS = new_definition
 `source_rootParams ctx ds <=> ALL(\x. source_fvarRange x<=source_hiAt ctx 0)ds`;;
let SOURCE_NEST_WALK_STACK = new_definition
 `source_nestWalkStack ctx(prog:source_nest_hole list)ds=if source_rootParams ctx ds then [] else prog`;;
let SOURCE_NEST_CONT_NEW = new_definition
 `source_nestContNew ctx r env rec prog kb n us ds np cty st=
   let wp=source_nestWalkStack ctx prog ds in
   source_bind(source_nestGrowGroup ctx(source_hiAt ctx(LENGTH wp))us ds(source_nestFrameMates ctx n)[(n,cty)])(\grp.
   let act=source_stateActive st in
   let st0=SourceNestState(source_stateKeys st)(APPEND(MAP(\p. SourceNestKey(FST p)us ds)grp)act)(source_stateCtorNfs st) in
   source_bind(source_nestFrame ctx r env rec wp(source_hiAt ctx(LENGTH wp))us ds np grp st0)(\st1.
    INR(SourceNested(~(kb=0)),SourceNestState
      (if source_rootParams ctx ds then source_nestAcceptGroup us ds grp(source_stateKeys st1) else source_stateKeys st1)
      act(source_stateCtorNfs st1))))`;;
let SOURCE_NEST_CONT_KEY = new_definition
 `source_nestContKey ctx r env rec prog kb n us ds np cty st=
   if EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive st) then source_fail SourceInvalid SourceActiveContainer
   else if source_rootParams ctx ds /\ EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st)
     then INR(SourceNested(~(kb=0)),st) else source_nestContNew ctx r env rec prog kb n us ds np cty st`;;
let SOURCE_NEST_CONT = new_definition
 `source_nestCont ctx r env rec prog kb n us args st=
   source_bind(source_unwrap SourceInvalid SourceNonValidOccurrence(source_nestContainer ctx n))(\q.
   source_bind(source_guard(~(LENGTH args<FST q) /\ ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)
     (source_drop(FST q)args))SourceInvalid SourceNonValidOccurrence)(\unused.
   source_bind(source_guard(~(n=quotName))SourceInvalid SourceNonValidOccurrence)(\unused.
   source_bind(source_guard(ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH prog))(source_take(FST q)args))SourceInvalid SourceContainerLocalVariable)(\unused.
   source_bind(source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take(FST q)args)))(\ni.
   source_bind(source_guard(LENGTH args=FST q+FST ni)SourceInvalid SourceContainerArity)(\unused.
    source_nestContKey ctx r env rec prog kb n us(source_take(FST q)args)(FST q)(SND ni)st))))))`;;
let SOURCE_NEST_CONT_ACTIVE = prove
 (`!ctx r env rec prog kb n us ds np cty st.
   EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive st) ==>
   source_nestContKey ctx r env rec prog kb n us ds np cty st=source_fail SourceInvalid SourceActiveContainer`,
  SIMP_TAC[SOURCE_NEST_CONT_KEY]);;
let SOURCE_NEST_CONT_REUSE = prove
 (`!ctx r env rec prog kb n us ds np cty st.
   ~EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive st) /\ source_rootParams ctx ds /\
   EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st) ==>
   source_nestContKey ctx r env rec prog kb n us ds np cty st=INR(SourceNested(~(kb=0)),st)`,
  SIMP_TAC[SOURCE_NEST_CONT_KEY]);;
let SOURCE_ERASE_NAME_DUPS_MEM = prove
 (`!names acc n. MEM n(source_eraseNameDupsGo acc names) <=> MEM n acc \/ MEM n names`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_ERASE_NAME_DUPS_GO;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM_APPEND;MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_FRAME_MATES_OTHER = prove
 (`!ctx c n. MEM n(source_nestFrameMates ctx c) <=> ~(n=c) /\ MEM n(source_nestBlockOf ctx c)`,
  REWRITE_TAC[SOURCE_NEST_FRAME_MATES;MEM_FILTER;SOURCE_ERASE_NAME_DUPS;SOURCE_ERASE_NAME_DUPS_MEM;MEM]);;
let source_nest_frames_theorems = [
 "SOURCE_NEST_CONT_ACTIVE",SOURCE_NEST_CONT_ACTIVE;
 "SOURCE_NEST_CONT_REUSE",SOURCE_NEST_CONT_REUSE;
 "SOURCE_ERASE_NAME_DUPS_MEM",SOURCE_ERASE_NAME_DUPS_MEM;
 "SOURCE_NEST_FRAME_MATES_OTHER",SOURCE_NEST_FRAME_MATES_OTHER];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST FRAMES VERIFIED] %s\n%!" name)source_nest_frames_theorems;;
