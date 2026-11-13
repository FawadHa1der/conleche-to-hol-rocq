(* Exact BlockParts.lean recognition: ordered former/constructor/recursor
   regions, record counts, result-head grouping and recursor major targets. *)
open Con_leche;;
open Source_syntax;;
open Source_canon;;
open Source_declaration_checks;;
open Source_block_shape;;
let SOURCE_BLOCK_MEMBER_INDEX = new_definition
 `source_memberIdxAt names lvls e=match e with EConst n us -> if us=lvls then source_findIndex n names else NONE | _ -> NONE`;;
let SOURCE_BLOCK_REC_TARGET_OF = new_definition
 `source_recTargetOf names mi ty=match source_stripPis mi ty with
   SOME(bs,EForall dom body) -> (match getAppFn dom with EConst n us -> 
     (match source_findIndex n names with NONE -> LENGTH names | SOME i -> i) | _ -> LENGTH names)
   | _ -> LENGTH names`;;
let SOURCE_BLOCK_SPLIT_RECS = new_recursive_definition list_RECURSION
 `(source_blockSplitRecs []=SOME []) /\
  (!ci rest. source_blockSplitRecs(CONS ci rest)=match ci with
   CIRec cv mi rp rules -> source_optionMap(CONS(cv,mi,rp,rules))(source_blockSplitRecs rest) | _ -> NONE)`;;
let SOURCE_BLOCK_SPLIT_CTORS = new_recursive_definition list_RECURSION
 `(source_blockSplitCtors []=SOME([],[])) /\
  (!ci rest. source_blockSplitCtors(CONS ci rest)=match ci with
   CICtor cv np nf -> source_optionMap(\q. (CONS(cv,np,nf)(FST q),SND q))(source_blockSplitCtors rest)
   | _ -> source_optionMap(\rs. ([],rs))(source_blockSplitRecs(CONS ci rest)))`;;
let SOURCE_BLOCK_SPLIT = new_recursive_definition list_RECURSION
 `(source_blockSplit []=SOME([],[],[])) /\
  (!ci rest. source_blockSplit(CONS ci rest)=match ci with
   CIIndAll cv caps -> source_optionMap(\q. (CONS cv(FST q),SND q))(source_blockSplit rest)
   | _ -> source_optionMap(\q. ([],q))(source_blockSplitCtors(CONS ci rest)))`;;
let SOURCE_BLOCK_COUNTS = new_definition
 `source_blockCounts np k nc nr cv (r:(num#num)option)=
  match source_piBinders(cv_type cv) with
   bs,ESort u -> if np<=LENGTH bs then SOME(np,LENGTH bs-np) else NONE
   | _ -> match r with NONE -> NONE | SOME(mi,rp) -> 
     if rp<nc+k \/ mi<rp then NONE else if rp-(nc+k)=np then SOME(np,mi-rp)
     else if k<nr /\ (np+nr)+nc<=rp then SOME(np,mi-rp) else NONE`;;
let SOURCE_BLOCK_CTOR_MEMBER = new_definition
 `source_ctorMember names lps np c=match source_stripPis(np+SND c)(cv_type(FST c)) with
   NONE -> NONE | SOME(bs,body) -> source_memberIdxAt names(MAP LParam lps)(getAppFn body)`;;
let SOURCE_BLOCK_GROUPS = new_definition
 `source_blockGroups names lps np k cs=if k=1 then [cs]
   else MAP(\m. FILTER(\c. source_ctorMember names lps np c=SOME m)cs)(list_of_seq(\i. i)k)`;;
let SOURCE_BLOCK_MEMBER_COUNTS = new_recursive_definition list_RECURSION
 `(!np k nc names rs m. source_blockMemberCounts np k nc names rs m []=SOME []) /\
  (!cv ts np k nc names rs m. source_blockMemberCounts np k nc names rs m(CONS cv ts)=
   let rec=source_optionMap(\q:constant_val#num#num#(rec_rule list). (FST(SND q),FST(SND(SND q))))
     (source_find(\q:constant_val#num#num#(rec_rule list). source_recTargetOf names(FST(SND q))(cv_type(FST q))=m)rs) in
   match source_blockCounts np k nc(LENGTH rs)cv rec with NONE -> NONE | SOME cnt -> 
    source_optionMap(CONS(SND cnt))(source_blockMemberCounts np k nc names rs(SUC m)ts))`;;
let SOURCE_BLOCK_SHAPE = new_definition
 `source_blockShape np block=match source_blockSplit block with NONE -> NONE | SOME(cvTs,cs,rs) -> 
  (match cvTs,rs with CONS cvT0 ts,CONS(cvR0,raw)rest -> ( 
   let lps=cv_lparams cvT0 in let names=MAP cv_name cvTs in let k=LENGTH cvTs in
   match source_blockMemberCounts np k(LENGTH cs)names rs 0 cvTs with NONE -> NONE | SOME ns -> 
    if ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvTs /\
       ALL(\r:constant_val#num#num#(rec_rule list). ~MEM(cv_name(FST r))source_reservedBasisNames)rs /\
       ALL(\cv. cv_lparams cv=lps)cvTs /\
       ALL(\c:constant_val#num#num. FST(SND c)=np /\ cv_lparams(FST c)=lps /\ ~MEM(cv_name(FST c))source_reservedBasisNames)cs then
     let sort=match source_stripPis(np+(if ns=[] then 0 else HD ns))(cv_type cvT0) with SOME(bs,ESort s) -> s | _ -> LZero in
     let ctors=MAP(\c:constant_val#num#num. (FST c,SND(SND c)))cs in
     let groups=source_blockGroups names lps np k ctors in
     let members=MAP(\a. SourceMemberShape(FST(FST a))(SND(FST a))(SND a))(source_zip(source_zip cvTs ns)groups) in
     let recs=MAP(\r:constant_val#num#num#(rec_rule list). SourceRecShape(FST r)(FST(SND(SND r)))(FST(SND r))
       (source_recTargetOf names(FST(SND r))(cv_type(FST r)))(MAP rr_rhs(SND(SND(SND r)))))rs in
     let large=match cv_lparams cvR0 with CONS elim relps -> if relps=lps /\ ~MEM elim lps then SOME elim else NONE | [] -> NONE in
     match large with SOME elim -> SOME(SourceBlockShape members recs np elim sort T(uc_equiv sort LZero=SOME T))
       | NONE -> SOME(SourceBlockShape members recs np NAnon sort F(uc_equiv sort LZero=SOME T))
    else NONE)
  | _ -> NONE)`;;
let SOURCE_BLOCK_SPLIT_EMPTY = prove
 (`source_blockSplit []=SOME([],[],[])`,REWRITE_TAC[SOURCE_BLOCK_SPLIT]);;
let SOURCE_BLOCK_COUNTS_SORT = prove
 (`!np k nc nr cv r bs u. source_piBinders(cv_type cv)=(bs,ESort u) ==>
   source_blockCounts np k nc nr cv r=if np<=LENGTH bs then SOME(np,LENGTH bs-np) else NONE`,
  SIMP_TAC[SOURCE_BLOCK_COUNTS]);;
let SOURCE_BLOCK_GROUPS_SINGLE = prove
 (`!names lps np cs. source_blockGroups names lps np 1 cs=[cs]`,REWRITE_TAC[SOURCE_BLOCK_GROUPS]);;
let SOURCE_BLOCK_GROUPS_LENGTH = prove
 (`!names lps np k cs. LENGTH(source_blockGroups names lps np k cs)=k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_GROUPS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_MAP;LENGTH_LIST_OF_SEQ;GSYM ONE]);;
let SOURCE_BLOCK_MEMBER_COUNTS_LENGTH = prove
 (`!ts np k nc names rs m ns. source_blockMemberCounts np k nc names rs m ts=SOME ns ==> LENGTH ns=LENGTH ts`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_COUNTS;LET_DEF;LET_END_DEF] THENL
   [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH];
    STRUCT_CASES_TAC(ISPEC
     `source_blockCounts np k nc(LENGTH rs)h(source_optionMap(\q:constant_val#num#num#(rec_rule list). (FST(SND q),FST(SND(SND q))))
       (source_find(\q:constant_val#num#num#(rec_rule list). source_recTargetOf names(FST(SND q))(cv_type(FST q))=m)rs))`
     (cases "option")) THEN REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `tail:num list` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]]);;
let source_block_parts_theorems = [
 "SOURCE_BLOCK_SPLIT_EMPTY",SOURCE_BLOCK_SPLIT_EMPTY;
 "SOURCE_BLOCK_COUNTS_SORT",SOURCE_BLOCK_COUNTS_SORT;
 "SOURCE_BLOCK_GROUPS_SINGLE",SOURCE_BLOCK_GROUPS_SINGLE;
 "SOURCE_BLOCK_GROUPS_LENGTH",SOURCE_BLOCK_GROUPS_LENGTH;
 "SOURCE_BLOCK_MEMBER_COUNTS_LENGTH",SOURCE_BLOCK_MEMBER_COUNTS_LENGTH];;
let () = List.iter (fun (name,th)  ->  if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BLOCK PARTS VERIFIED] %s\n%!" name) source_block_parts_theorems;;
