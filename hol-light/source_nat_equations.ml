(* Exact pre-insertion recurrence equations and their short-circuit checker. *)
open Con_leche;;
open Source_native;;
open Source_inference;;
open Source_semantic_services;;
open Source_nat_pins;;
let SOURCE_NAT_AP1 = new_definition `source_natAp1 n a=EApp(EConst n [])a`;;
let SOURCE_NAT_AP2 = new_definition `source_natAp2 n a b=EApp(EApp(EConst n [])a)b`;;
let SOURCE_NAT_EQUATIONS = new_definition
 `source_natOpEquations d c = let x=EFVar d (EConst natName []) in let y=EFVar (d+1)(EConst natName []) in
   let z=EConst natZeroName [] in let s=source_natAp1 natSuccName in
   let bt=EConst source_boolTrueName [] in let bf=EConst source_boolFalseName [] in
   if c=source_natPredName then [(source_natAp1 c z,z);(source_natAp1 c (s x),x)] else
   if c=source_natAddName then [(source_natAp2 c x z,x);(source_natAp2 c x (s y),s(source_natAp2 c x y))] else
   if c=source_natSubName then [(source_natAp2 c x z,x);(source_natAp2 c x (s y),source_natAp1 source_natPredName(source_natAp2 c x y))] else
   if c=source_natMulName then [(source_natAp2 c x z,z);(source_natAp2 c x (s y),source_natAp2 source_natAddName(source_natAp2 c x y)x)] else
   if c=source_natPowName then [(source_natAp2 c x z,s z);(source_natAp2 c x (s y),source_natAp2 source_natMulName(source_natAp2 c x y)x)] else
   if c=source_natBeqName then [(source_natAp2 c z z,bt);(source_natAp2 c z (s y),bf);
     (source_natAp2 c (s x) z,bf);(source_natAp2 c (s x)(s y),source_natAp2 c x y)] else
   if c=source_natBleName then [(source_natAp2 c z y,bt);(source_natAp2 c (s x)z,bf);
     (source_natAp2 c (s x)(s y),source_natAp2 c x y)] else []`;;
let SOURCE_SUBST_CONST0 = new_recursive_definition expr_RECURSION
 `(!n r i. source_substConst0 n r (EBVar i)=EBVar i) /\
  (!n r i ty. source_substConst0 n r (EFVar i ty)=EFVar i ty) /\
  (!n r u. source_substConst0 n r (ESort u)=ESort u) /\
  (!n r c us. source_substConst0 n r (EConst c us)=if c=n /\ us=[] then r else EConst c us) /\
  (!n r f a. source_substConst0 n r (EApp f a)=EApp(source_substConst0 n r f)(source_substConst0 n r a)) /\
  (!n r A b. source_substConst0 n r (ELam A b)=ELam A b) /\
  (!n r A B. source_substConst0 n r (EForall A B)=EForall A B) /\
  (!n r A v b. source_substConst0 n r (ELet A v b)=ELet A v b) /\
  (!n r l. source_substConst0 n r (ELit l)=ELit l) /\
  (!n r s i e. source_substConst0 n r (EProj s i e)=EProj s i e)`;;
let SOURCE_CERTIFY_NAT_EQUATIONS = new_recursive_definition list_RECURSION
 `(!r env. source_certifyNatEqs r env []=INR T) /\
  (!r env eq rest. source_certifyNatEqs r env (CONS eq rest)=
    source_bind(source_call_defeq r env 2 (FST eq)(SND eq))(\ok. if ok then source_certifyNatEqs r env rest else INR F))`;;
let SOURCE_CERTIFY_NAT_RUN = prove
 (`!eqs r env. source_certifyNatEqs r env eqs=INR T <=>
   ALL (\eq. source_call_defeq r env 2 (FST eq)(SND eq)=INR T)eqs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CERTIFY_NAT_EQUATIONS; ALL; SOURCE_BIND_SUCCESS;
    EXISTS_BOOL_THM; injectivity "sum"]);;
let SOURCE_CERTIFY_NAT_FALSE_FIRST = prove
 (`!r env eq rest. source_call_defeq r env 2 (FST eq)(SND eq)=INR F ==>
   source_certifyNatEqs r env (CONS eq rest)=INR F`,
  SIMP_TAC[SOURCE_CERTIFY_NAT_EQUATIONS; SOURCE_BIND_INR]);;
let SOURCE_CERTIFY_NAT_ERROR_FIRST = prove
 (`!r env eq rest err. source_call_defeq r env 2 (FST eq)(SND eq)=INL err ==>
   source_certifyNatEqs r env (CONS eq rest)=INL err`,
  SIMP_TAC[SOURCE_CERTIFY_NAT_EQUATIONS; SOURCE_BIND_INL]);;
let SOURCE_CERTIFY_NAT_CLAIMS = prove
 (`!S cval env phi r eqs. source_callsSound S cval env phi r /\ source_certifyNatEqs r env eqs=INR T ==>
   ALL (\eq. source_defeqClaim S cval env phi 2 (FST eq)(SND eq))eqs`,
  REWRITE_TAC[SOURCE_CERTIFY_NAT_RUN; GSYM ALL_MEM; SOURCE_CALLS_SOUND] THEN MESON_TAC[]);;
let SOURCE_SUBST_CONST0_SELF = prove
 (`!n r. source_substConst0 n r (EConst n [])=r`, REWRITE_TAC[SOURCE_SUBST_CONST0]);;
let SOURCE_SUBST_CONST0_BINDERS = prove
 (`!n r A b i ty. source_substConst0 n r (ELam A b)=ELam A b /\
   source_substConst0 n r (EForall A b)=EForall A b /\ source_substConst0 n r (EFVar i ty)=EFVar i ty`,
  REWRITE_TAC[SOURCE_SUBST_CONST0]);;
let source_nat_equations_theorems = [
 "SOURCE_CERTIFY_NAT_RUN",SOURCE_CERTIFY_NAT_RUN;
 "SOURCE_CERTIFY_NAT_FALSE_FIRST",SOURCE_CERTIFY_NAT_FALSE_FIRST;
 "SOURCE_CERTIFY_NAT_ERROR_FIRST",SOURCE_CERTIFY_NAT_ERROR_FIRST;
 "SOURCE_CERTIFY_NAT_CLAIMS",SOURCE_CERTIFY_NAT_CLAIMS;
 "SOURCE_SUBST_CONST0_SELF",SOURCE_SUBST_CONST0_SELF;
 "SOURCE_SUBST_CONST0_BINDERS",SOURCE_SUBST_CONST0_BINDERS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT EQUATIONS VERIFIED] %s\n%!" name) source_nat_equations_theorems;;
