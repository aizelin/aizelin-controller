**Français** · [English](conception.en.md)

# Conception

## Système
Un chariot sur une piste [0, L], en temps discret et en entiers. État : position `x`, vitesse `v`. Commande `u` (accélération, |u| ≤ U) ; perturbation `d` (|d| ≤ D, choisie par un adversaire, inconnue au moment de commander) avec 0 ≤ D < U.

Un pas : `v' = v + u + d`, puis `x' = x + v'`.

## Propriété de sûreté
Depuis un état de l'invariant (tout état au repos sur la piste) et sous la condition sur les paramètres ci-dessous, le chariot ne quitte jamais la piste (0 ≤ x ≤ L) aux instants d'échantillonnage, pour toute suite de perturbations admissibles et quelle que soit la commande nominale (réglage, joystick, réseau de neurones : une entrée arbitraire).

## Invariant
Au freinage maximal, la décélération garantie est b = U − D. La distance encore parcourue depuis une vitesse w est la somme des vitesses des pas de freinage : dist(w) = (w − b) + (w − 2b) + … (termes positifs), soit, avec n = ⌊w / b⌋, dist(w) = n·w − b·n(n+1)/2.

`safe(x, v)` : dist(−v) ≤ x et x + dist(v) ≤ L. On peut encore s'arrêter avant chacun des deux murs.

## Filtre
La commande nominale saturée est appliquée si les deux perturbations extrêmes (d = −D et d = D) laissent l'état dans `safe` (l'état suivant est monotone en d : les extrêmes suffisent). Sinon le repli vise la vitesse D en direction du milieu de la piste.

Condition sur les paramètres : 2·margin ≤ L, avec margin = 2D + dist(2D). Elle assure que le repli conserve `safe` partout, y compris au voisinage d'un mur quand il faut repartir de l'autre côté.

## Ce qui est vérifié
- État initial : tout état au repos sur la piste vérifie `safe` (`safe_rest`).
- Tous les chemins : le repli conserve `safe` quel que soit d (`backup_safe`), donc le filtre aussi (`filter_safe`), donc toute exécution reste sur la piste (`run_in_track`).
- Exactitude de la garde : le filtre ne remplace la commande que si une perturbation admissible ferait sortir de `safe` (`filter_minimal`).
- Maximalité : hors de `safe`, une perturbation constante sort le chariot de la piste quelle que soit la loi de commande (`safe_iff_viable`). L'invariant n'est donc pas une approximation prudente : c'est le plus grand ensemble sûr.

## Capteur imparfait (spécification seulement)
`spec/NoisyController.v` : le filtre ne voit qu'une mesure (xm, vm) avec |xm − x| ≤ e et |vm − v| ≤ f, erreurs choisies à chaque pas par l'adversaire. Le code bedrock2, le binaire et la boucle réalisent le filtre pour capteur exact : ce qui suit ne porte pas sur eux.

- Invariant : `safe`, inchangé, sur l'état vrai.
- Garde : la commande est acceptée si tout état compatible avec la mesure reste dans `safe` ; deux coins suffisent, (xm − e, vm − f) avec d = −D et (xm + e, vm + f) avec d = D (`nokb_exact`, `nfilter_minimal`).
- Repli : viser la vitesse D + f vers le milieu, au lieu de D. La vitesse vraie obtenue est alors entre 0 et 2(D + f), ou le freinage est maximal (`nbackup_safe`).
- Condition : 2·M + 2e ≤ L, avec M = 2(D + f) + dist(2(D + f)). Elle est suffisante ; sa nécessité n'est pas étudiée.
- Résultats : `nfilter_safe`, `nrun_in_track` ; `safe_iff_nviable` : sous cette condition, `safe` est aussi l'ensemble des états d'où une loi bornée, fonction de la mesure courante, tient la piste. Avec e = f = 0, c'est le filtre de `Controller.v` (`nfilter_exact_sensor`).
- Retard d'un pas : le filtre reçoit la mesure de l'état précédent et prédit l'état courant avec sa propre commande précédente et d = 0. L'erreur de cette estimation est au plus e + f + D en position et f + D en vitesse : le résultat précédent s'applique avec ces bornes (`drun_in_track`). L'estimation initiale doit les respecter. Un retard plus long ou une mesure perdue ne sont pas traités.

Témoin et cas fautifs (`spec/TestNoisyController.v`, L = 100, U = 5, D = 2) : depuis (50, 0), avec une erreur d'une unité sur la seule position, le filtre de `Controller.v` mène à (−1, −2) en 7 pas ; sur la seule vitesse, à (−1, −5) en 6 pas. Il sort aussi avec un pas de retard et un capteur exact, avec ou sans prédiction. Le filtre renforcé reste sur la piste.

## Théorème sur le binaire
`ctl_step_binary` (`proofs/ControllerE2E.v`) compose la preuve du code bedrock2 (`proofs/CtlStep.v`) avec la correction du compilateur (`compiler_correct_wp`). Il porte sur les 964 octets `binary_ctl` et sur `Run.run1 RV32IM` de la machine `Minimal` de riscv-coq.

Hypothèses sur l'état initial, pour tout état, toute adresse et toute mémoire restante `R` :
- Mémoire : le binaire en `p_funcs`, la zone de pile [`stack_lo`, `stack_hi`[, les 4 mots de `st` (`x`, `v`, commande nominale, sortie) et `R` sont deux à deux disjoints.
- Chargement : `p_funcs` multiple de 4 ; les octets du binaire sont exécutables.
- Pile : au moins 50 mots, taille multiple de 4.
- ABI : `pc` = `p_funcs` (point d'entrée de `ctl_step`), `nextPc` = `pc` + 4, `ra` = adresse de retour multiple de 4, `sp` = `stack_hi`, `a0` = `st`, `a1` = L, `a2` = U, `a3` = D, les 31 registres définis, trace de fuite présente (champ fantôme de riscv-coq).
- Physique : 0 ≤ D < U ≤ 8191, 0 ≤ L ≤ 32767, 2·margin ≤ L, (`x`, `v`) dans `safe` (mots signés).

Conclusion : après un nombre fini de pas sans échec, `pc` = adresse de retour ; le quatrième mot vaut `filter` ; binaire, entrées et `R` inchangés ; registres préservés hors `ra`, temporaires et arguments ; aucune entrée-sortie ; pour tout |d| ≤ D l'état suivant est dans `safe` et sur la piste.

`proofs/ControllerWitness.v` construit un état qui vérifie ces hypothèses, pour tout (`x`, `v`) de `safe`, avec L = 10000, U = 100, D = 10 (`ctl_step_binary_init`), et calcule deux exécutions sans passer par le compilateur prouvé.

## Boucle et démarrage
Programme (`src/ControllerBoot.v`, 11 instructions à l'adresse 0, puis `ctl_step` à l'adresse 44) : fixer `sp` ; puis sans fin charger les arguments, appeler `ctl_step` sur le bloc d'entrées-sorties, écrire 1 dans `strobe`, attendre que `strobe` revienne à 0.

| Adresse | Contenu | Écrit par |
|---|---|---|
| 0 à 1007 | amorce et `ctl_step` | personne |
| 1008 à 1263 | pile (64 mots, 50 requis) | programme |
| 1264, 1268, 1272 | capteur : `x`, `v`, commande nominale | environnement |
| 1276 | actionneur : commande appliquée | programme |
| 1280 | `strobe` | programme (1), environnement (0) |
| 1284, 1288, 1292 | L, U, D | personne |

Environnement : un pas n'est possible que si `strobe` = 1, avec un délai quelconque. Il lit la commande `u` à 1276, choisit `d` (|d| ≤ D) et la commande nominale suivante, avance le chariot d'un pas (`plant`), écrit le nouvel état dans le capteur et remet `strobe` à 0. Le système bouclé entrelace librement ces pas et ceux du processeur.

État initial : `pc` = 0, `nextPc` = 4, 31 registres définis de valeurs quelconques, pile et actionneur quelconques, capteur égal à l'état du chariot, dans `safe` (tout état au repos sur la piste), `strobe` = 0.

Invariant : le chariot est dans `safe`, et le processeur atteint en un nombre fini de pas, `strobe` restant à 0 en chemin, un état d'attente (`pc` dans la boucle d'attente, `strobe` = 1, actionneur égal à `filter`). L'environnement ne peut donc agir que dans un état d'attente. Il tient à l'état initial (chemin : `sp`, un tour de boucle), sur la boucle d'attente (les deux instructions, avant ou après le pas d'environnement) et après un pas d'environnement (chemin : fin d'attente, saut, un tour de boucle).

`strobe` reste à 0 pendant `ctl_step` : la preuve du compilateur est appliquée à la mémoire privée du mot `strobe`, et un pas riscv-coq qui réussit sur une mémoire réussit à l'identique sur une mémoire plus grande (`proofs/ControllerFrame.v`), sans toucher les adresses ajoutées.

Théorèmes (`proofs/ControllerLoop.v`), pour tous L, U, D tels que 0 ≤ D < U ≤ 8191, 0 ≤ L ≤ 32767 et 2·margin ≤ L :
- `loop_safe` : à toute étape atteinte depuis le reset, le chariot est dans `safe` et sur la piste, le processeur n'échoue pas, et quand `strobe` = 1 l'actionneur porte `filter` appliqué à la mesure et à la commande nominale du capteur ;
- `loop_progress` : de toute étape atteinte, un nombre fini de pas du processeur publie une commande (`strobe` = 1) ;
- `loop_follows_model` : pour toute suite de perturbations admissibles et de commandes nominales, il existe une exécution depuis le reset qui mène à l'état que donne le modèle.

Témoin et contre-épreuve (`proofs/ControllerLoopWitness.v`, L = 10000, U = 100, D = 10) : un état au reset concret vérifie toutes les hypothèses. Depuis (9800, 0), avec la commande nominale +100 et la perturbation +10, l'exécution calculée applique la nominale, puis la remplace, et mène à (9930, 20). Avec une amorce dont deux instructions copient la nominale dans l'actionneur sans appeler `ctl_step`, le même environnement mène à (10130, 220), hors de la piste.

## Gardes affaiblies
`spec/TestController.v` calcule les sorties de piste pour deux variantes : vérifier seulement la position suivante (sans distance d'arrêt), et ignorer la perturbation.

## Hors périmètre
Le modèle est le modèle : pas de dynamique continue ni de saturation de vitesse. Bruit de mesure borné et retard d'un pas : dans la spécification seulement, pas dans le code ni le binaire. Les valeurs sont des entiers dans les unités du capteur.
