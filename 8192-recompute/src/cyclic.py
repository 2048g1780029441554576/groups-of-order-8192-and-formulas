def zyklisch_count(d):
    """Anzahl Isomorphietypen mit Profil [d, 1^m] für m >= 2 (unabhängig von m!).
    Gibt (zentral, nichtzentral, gesamt) zurück.
    """
    if d == 1:
        return (1, 0, 1)  # zyklische Gruppe C_{2^(m+1)}
    zentral = d
    m = d - 1
    nichtzentral = 0
    for s in range(m // 2 + 1):
        r = m - 2 * s
        nichtzentral += 2 * (int(r > 0) + int(s > 0)) + int(r > 0) * (
            int(s > 0) + 1 + int(r >= 2)
        )
    return (zentral, nichtzentral, zentral + nichtzentral)


